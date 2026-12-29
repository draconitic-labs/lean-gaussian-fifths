module

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
A descent for two quartics associated to the fifth power of a Gaussian integer.
All variables in the descent are nonnegative integers.
-/
namespace Fifth

private theorem p5 : Nat.Prime 5 := by decide

private theorem power_split {a b c n : ℕ} (hab : a.Coprime b)
    (hm : a*b = c^n) : ∃ x, a = x^n := by
  apply exists_eq_pow_of_mul_eq_pow _ hm
  change IsUnit (a.gcd b)
  rw [hab.gcd_eq_one]
  exact isUnit_one

private theorem factor_ordered {u v d h : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : u.Coprime v) (hn : ¬ 5 ∣ u)
    (hp : u*v = 5*h^2*d^4) :
    ∃ r t, r*t = d ∧ r.Coprime t ∧ ¬ 5 ∣ r ∧ u+v = r^4 + 5*h^2*t^4 := by
  have h5 := p5.coprime_iff_not_dvd.mpr hn
  have hK : Nat.Coprime (5*h^2) u := by
    rcases hh with rfl | rfl
    · simpa using h5
    · exact h5.mul_left (h5.pow_left 2)
  have hv : 5*h^2 ∣ v :=
    hK.dvd_of_dvd_mul_left (by rw [hp]; exact dvd_mul_right _ _)
  obtain ⟨b,rfl⟩ := hv
  have he : u*b = d^4 := by
    rw [mul_left_comm] at hp
    exact Nat.eq_of_mul_eq_mul_left (by rcases hh with rfl | rfl <;> decide) hp
  have hub := Nat.Coprime.coprime_dvd_right (dvd_mul_left b _) hc
  obtain ⟨r,hr⟩ := power_split hub he
  obtain ⟨t,ht⟩ := power_split hub.symm ((mul_comm b u).trans he)
  subst u b
  refine ⟨r,t, Nat.pow_left_injective (n := 4) (by decide) ?_, ?_, ?_, rfl⟩
  · exact (mul_pow r t 4).trans he
  · exact Nat.Coprime.of_dvd (dvd_pow_self _ (by decide : 4 ≠ 0))
      (dvd_pow_self _ (by decide : 4 ≠ 0)) hub
  · exact fun h => hn (dvd_pow h (by decide))

private theorem factor {u v d h : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : (u+v).Coprime (5*d)) (hp : u*v = 5*h^2*d^4) :
    ∃ r t, r*t = d ∧ r.Coprime t ∧ ¬ 5 ∣ r ∧ u+v = r^4 + 5*h^2*t^4 := by
  have hc5 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 5 d) hc
  have hcd := Nat.Coprime.coprime_dvd_right (dvd_mul_left d 5) hc
  have hv : (u+v).Coprime (u*v) := by
    rw [hp]
    apply Nat.Coprime.mul_right _ (hcd.pow_right 4)
    rcases hh with rfl | rfl
    · simpa using hc5
    · exact hc5.mul_right (hc5.pow_right 2)
  have hx := Nat.Coprime.of_dvd_left (dvd_mul_right u v) hv.symm
  rw [add_comm] at hx
  have hu := Nat.coprime_add_self_right.mp hx
  by_cases h5 : 5 ∣ u
  · have h5v := p5.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h5 hu)
    rw [add_comm]
    exact factor_ordered hh hu.symm h5v ((mul_comm v u).trans hp)
  · exact factor_ordered hh hu h5 hp


private theorem squares (n : ℕ) :
    (2 ∣ n ∧ ∃ t, n^2 = 4*t) ∨ (n%2 = 1 ∧ ∃ t, n^2 = 8*t+1) := by
  by_cases e : 2 ∣ n
  · refine .inl ⟨e, ?_⟩
    obtain ⟨k,rfl⟩ := e
    exact ⟨k^2, by ring⟩
  refine .inr ⟨by omega, ?_⟩
  have h : n = 4*(n/4)+1 ∨ n = 4*(n/4)+3 := by omega
  generalize n/4 = k at h
  rcases h with rfl | rfl
  · exact ⟨2*k^2+k, by ring⟩
  · exact ⟨2*k^2+3*k+1, by ring⟩

private theorem sq16 (z : ℕ) :
    z^2%16 = 0 ∨ z^2%16 = 1 ∨ z^2%16 = 4 ∨ z^2%16 = 9 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt z (show 0 < 16 by decide)
  generalize z%16 = r at *
  interval_cases r <;> decide

private def Relation (h c d z : ℕ) :=
  z^2 + 10*h*c^2*d^2 = c^4 + 5*h^2*d^4

private theorem parity {h c d z : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : c.Coprime d) (he : Relation h c d z) :
    c%2 = 1 ∧ 2 ∣ d := by
  unfold Relation at he
  have hz := sq16 z
  rw [show c^4=(c^2)^2 by ring, show d^4=(d^2)^2 by ring] at he
  rcases squares c with ⟨ec,a,ea⟩ | ⟨oc,a,ea⟩ <;>
    rcases squares d with ⟨ed,b,eb⟩ | ⟨od,b,eb⟩
  · have := Nat.Coprime.of_dvd ec ed hc
    exact absurd this (by decide)
  · rw [ea, eb] at he
    rcases hh with rfl | rfl <;> ring_nf at he <;> omega
  · exact ⟨oc,ed⟩
  · rw [ea, eb] at he
    rcases hh with rfl | rfl <;> ring_nf at he <;> omega

private theorem no_five {h c d z : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : c.Coprime d) (he : Relation h c d z) :
    ¬ 5 ∣ c := by
  rintro ⟨m,rfl⟩
  have nd := p5.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (dvd_mul_right 5 m) hc)
  apply nd
  apply p5.dvd_of_dvd_pow (n := 4)
  unfold Relation at he
  rcases hh with rfl | rfl
  · ring_nf at he
    obtain ⟨k,rfl⟩ := p5.dvd_of_dvd_pow (m := z) (n := 2) (by omega)
    ring_nf at he
    omega
  · ring_nf at he
    obtain ⟨k,rfl⟩ := p5.dvd_of_dvd_pow (m := z) (n := 2) (by omega)
    ring_nf at he
    obtain ⟨j,rfl⟩ := p5.dvd_of_dvd_pow (m := k) (n := 2) (by omega)
    ring_nf at he
    omega

private theorem decompose {h d s w : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : s.Coprime (5*d)) (he : s^2 = w^2 + 4*(5*h^2*d^4)) :
    ∃ r t, r*t = d ∧ r.Coprime t ∧ ¬ 5 ∣ r ∧ s = r^4 + 5*h^2*t^4 := by
  have hsw : w ≤ s := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    omega
  have par : s%2 = w%2 := by
    rcases squares s with ⟨a,k,i⟩ | ⟨a,k,i⟩ <;>
      rcases squares w with ⟨b,j,l⟩ | ⟨b,j,l⟩ <;> omega
  let u := (s-w)/2
  let v := (s+w)/2
  have hu : u+v = s := by unfold u v; omega
  have hv : u+w = v := by unfold u v; omega
  have hp : u*v = 5*h^2*d^4 := by
    rw [← hu, ← hv] at he
    rw [← hv]
    nlinarith only [he]
  rw [← hu] at hc ⊢
  exact factor hh hc hp

private theorem sum_coprime {c d s k : ℕ} (h5 : ¬ 5 ∣ c) (hcd : c.Coprime d)
    (hs : s = c^2 + k*(5*d) ∨ c^2 = s + k*(5*d) ∨ k*(5*d) = c^2+s) :
    s.Coprime (5*d) := by
  have ha := ((p5.coprime_iff_not_dvd.mpr h5).symm.mul_right hcd).pow_left 2
  rcases hs with e | e | e
  · rw [e, Nat.coprime_add_mul_right_left]
    exact ha
  · rw [e, Nat.coprime_add_mul_right_left] at ha
    exact ha
  · apply Nat.coprime_of_dvd
    intro p hp ps pd
    have z : p ∣ c^2 := (Nat.dvd_add_iff_left ps).mpr (by rw [← e]; exact dvd_mul_of_dvd_right pd k)
    exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd z pd)

private theorem positive_side {h c d z : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : c.Coprime d) (he : Relation h c d z) :
    ∃ r t, r*t = d ∧ r.Coprime t ∧ ¬ 5 ∣ r ∧
      c^2 = r^4 + 5*h*r^2*t^2 + 5*h^2*t^4 := by
  have h5 := no_five hh hc he
  obtain ⟨oc,ed⟩ := parity hh hc he
  unfold Relation at he
  obtain ⟨s,hs⟩ : ∃ s, c^2 = s + 5*h*d^2 ∨ 5*h*d^2 = c^2+s := by
    by_cases hle : c^2 ≥ 5*h*d^2
    · exact ⟨c^2 - 5*h*d^2,.inl (by omega)⟩
    · exact ⟨5*h*d^2 - c^2,.inr (by omega)⟩
  have hsc : s.Coprime (5*d) := by
    apply sum_coprime (k := h*d) h5 hc
    rw [show h*d*(5*d)=5*h*d^2 by ring]
    exact Or.inr hs
  have hsq : s^2 = z^2 + 4*(5*h^2*d^4) := by
    rw [show c^4=(c^2)^2 by ring, show 5*h^2*d^4=5*(h^2*d^4) by ring] at he
    rcases hs with p | p
    · rw [p] at he
      nlinarith only [he]
    · have q := congrArg (fun u : ℕ => u^2) p
      have m := congrArg (fun u : ℕ => 2*c^2*u) p
      nlinarith only [q,m,he]
  obtain ⟨r,t,e,hr,hn,hx⟩ := decompose hh hsc hsq
  refine ⟨r,t,e,hr,hn,?_⟩
  rcases hs with p | p
  · rw [p, hx, ← e]; ring
  · obtain ⟨v,ev⟩ : ∃ v, c^2 = 8*v+1 := (squares c).resolve_left (by omega) |>.2
    obtain ⟨k,ek⟩ := ed
    rw [hx, ev, ek] at p
    rw [show r^4=(r^2)^2 by ring, show t^4=(t^2)^2 by ring] at p
    rcases squares r with ⟨_,i,ei⟩ | ⟨_,i,ei⟩ <;>
      rcases squares t with ⟨_,j,ej⟩ | ⟨_,j,ej⟩ <;>
      rw [ei,ej] at p <;> rcases hh with rfl | rfl <;> ring_nf at p <;> omega

private theorem both {x y : ℕ} (h : 0 < x*y) : 0 < x ∧ 0 < y := by
  cases x <;> cases y <;> simp_all

private theorem return_step {h a b w : ℕ} (hh : h = 1 ∨ h = 5)
    (h5 : ¬ 5 ∣ a) (hab : a.Coprime b) (hb : 0 < b)
    (he : (a^2 + 10*h*b^2)^2 = w^2 + 4*(5*h^2*b^4)) :
    ∃ x y, 0 < y ∧ y ≤ b ∧ x.Coprime y ∧ Relation h x y a := by
  have hc : (a^2 + 10*h*b^2).Coprime (5*b) := by
    apply sum_coprime (k := 2*h*b) h5 hab
    left
    ring
  obtain ⟨x,y,e,hy,_,ef⟩ := decompose hh hc he
  have hpos : 0 < x*y := by rwa [e]
  obtain ⟨px,py⟩ := both hpos
  refine ⟨x,y,py,?_,hy,?_⟩
  · rw [← e]; exact Nat.le_mul_of_pos_left y px
  · unfold Relation
    rw [← e,mul_pow] at ef
    nlinarith only [ef]

private theorem descend {h c d z : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : c.Coprime d) (hd : 0 < d) (he : Relation h c d z) :
    ∃ x y w, 0 < y ∧ y < d ∧ x.Coprime y ∧ Relation h x y w := by
  have ed := (parity hh hc he).2
  obtain ⟨r,t,e,ht,hn,eq⟩ := positive_side hh hc he
  have hpos : 0 < r*t := by rwa [e]
  obtain ⟨pr,pt⟩ := both hpos
  have td : t ≤ d := by rw [← e]; exact Nat.le_mul_of_pos_left t pr
  by_cases et : 2 ∣ t
  · obtain ⟨b,rfl⟩ := et
    have htb := ht.of_dvd_right (dvd_mul_left b 2)
    have hg : (r^2 + 10*h*b^2)^2 = c^2 + 4*(5*h^2*b^4) := by rw [eq]; ring
    obtain ⟨x,y,py,lt,hy,rel⟩ := return_step hh hn htb (by omega) hg
    exact ⟨x,y,r,py,by omega,hy,rel⟩
  · have h5 : ¬ 5 ∣ 2*r := by
      rw [p5.dvd_mul]
      exact not_or.mpr ⟨by decide, hn⟩
    have htr := (Nat.prime_two.coprime_iff_not_dvd.mpr et).mul_left ht
    have hg : ((2*r)^2 + 10*h*t^2)^2 = (4*c)^2 + 4*(5*h^2*t^4) := by
      rw [mul_pow 4 c 2, eq]; ring
    obtain ⟨x,y,py,lt,hy,rel⟩ := return_step hh h5 htr pt hg
    exact ⟨x,y,2*r,py,by omega,hy,rel⟩

/-- The two primitive quartic equations have no solution with positive second variable. -/
public theorem quartic {h c d z : ℕ} (hh : h = 1 ∨ h = 5)
    (hc : c.Coprime d) (hd : 0 < d) :
    z^2 + 10*h*c^2*d^2 ≠ c^4 + 5*h^2*d^4 := by
  intro he
  induction d using Nat.strong_induction_on generalizing c z with
  | ind d ih =>
    obtain ⟨x,y,w,py,lt,hy,rel⟩ := descend hh hc hd he
    exact ih y lt hy py rel


/-- The odd factor of the real component of (a + bi)^5, in absolute value. -/
public def block (a b : ℕ) :=
  (a^4 + 5*b^4 - 10*a^2*b^2) + (10*a^2*b^2 - (a^4 + 5*b^4))

private theorem parts (a b : ℕ) :
    a^4+5*b^4 = 10*a^2*b^2 + block a b ∨
    10*a^2*b^2 = a^4+5*b^4 + block a b := by
  unfold block
  omega

private theorem mod_four {a b : ℕ} (hp : a%2 ≠ b%2) :
    (a^4+5*b^4)%4 = 1 ∧ (10*a^2*b^2)%4 = 0 := by
  rw [show a^4=(a^2)^2 by ring, show b^4=(b^2)^2 by ring]
  rcases squares a with ⟨e,i,u⟩ | ⟨e,i,u⟩ <;>
    rcases squares b with ⟨f,j,v⟩ | ⟨f,j,v⟩ <;>
    first | omega | rw [u,v]; ring_nf; omega

private theorem extraction {m l z : ℕ} (hg : m.gcd l ∣ 5) (he : l*m = z^2) :
    (∃ t, m = t^2) ∨ (∃ t, m = 5*t^2) := by
  rcases (Nat.dvd_prime p5).mp hg with hc | hc
  · exact Or.inl (power_split hc ((mul_comm m l).trans he))
  right
  have hm : 5 ∣ m := hc ▸ Nat.gcd_dvd_left m l
  have hl : 5 ∣ l := hc ▸ Nat.gcd_dvd_right m l
  obtain ⟨u,rfl⟩ := hm
  obtain ⟨v,rfl⟩ := hl
  rw [Nat.gcd_mul_left] at hc
  have huv : u.Coprime v := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  obtain ⟨w,rfl⟩ := p5.dvd_of_dvd_pow (m := z) (n := 2)
    (by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_right 5 v) _)
  obtain ⟨t,ht⟩ := power_split huv (show u*v = w^2 by nlinarith only [he])
  exact ⟨t, by rw [ht]⟩

private theorem square_class {a b k z : ℕ} (hc : a.Coprime b)
    (hp : a%2 ≠ b%2) (hk : k = 1 ∨ k = 2)
    (he : k*a*block a b = z^2) :
    (∃ t, block a b = t^2) ∨ (∃ t, block a b = 5*t^2) := by
  apply extraction _ he
  let g := (block a b).gcd (k*a)
  have hm : g ∣ block a b := Nat.gcd_dvd_left _ _
  have hl : g ∣ k*a := Nat.gcd_dvd_right _ _
  have h2 : ¬2 ∣ block a b := by
    obtain ⟨hx,hy⟩ := mod_four hp
    rcases parts a b with p | p <;> omega
  have ha : g ∣ a := by
    rcases hk with rfl | rfl
    · simpa using hl
    · exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (show ¬2 ∣ g from fun e => h2 (e.trans hm))).symm).dvd_of_dvd_mul_left hl
  have hab : g.Coprime (b^4) := (hc.of_dvd_left ha).pow_right 4
  apply hab.dvd_of_dvd_mul_right
  have h4 : g ∣ a^4 := dvd_pow ha (by decide)
  have h3 : g ∣ 10*a^2*b^2 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow ha (by decide)) 10) _
  apply (Nat.dvd_add_iff_right h4).mpr
  rcases parts a b with p | p
  · rw [p]
    exact dvd_add h3 hm
  · exact (Nat.dvd_add_iff_left hm).mpr (p ▸ h3)

/-- Excludes both real squares (k = 2) and diagonal Gaussian squares (k = 1). -/
public theorem no_square {a b k z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hp : a%2 ≠ b%2) (hk : k = 1 ∨ k = 2) :
    k*a*block a b ≠ z^2 := by
  intro he
  obtain ⟨hx,hy⟩ := mod_four hp
  rcases square_class hc hp hk he with ⟨t,ht⟩ | ⟨t,ht⟩
  · rcases parts a b with p | p
    · apply quartic (z := t) (Or.inl rfl) hc hb
      nlinarith only [p,ht]
    · have := sq16 t; omega
  · rcases parts a b with p | p
    · rw [ht] at p
      have e5 : 5 ∣ a^4 := by rw [mul_assoc 10] at p; omega
      obtain ⟨x,rfl⟩ := p5.dvd_of_dvd_pow e5
      apply quartic (h := 5) (z := t) (Or.inr rfl)
        (hc.of_dvd_left (dvd_mul_left x 5)).symm (by omega)
      nlinarith only [p]
    · have := sq16 t; omega


private def component (a b : ℤ) := a * (a^4 + 5*b^4 - 10*a^2*b^2)

private theorem abs_component (a b : ℤ) :
    (component a b).natAbs = a.natAbs * block a.natAbs b.natAbs := by
  have e : a^4 + 5*b^4 - 10*a^2*b^2 =
      ((a.natAbs^4 + 5*b.natAbs^4 : ℕ) : ℤ) -
      ((10*a.natAbs^2*b.natAbs^2 : ℕ) : ℤ) := by
    push_cast
    rw [show |a|^4 = (|a|^2)^2 by ring, show |b|^4 = (|b|^2)^2 by ring,
        sq_abs, sq_abs]
    ring
  unfold component block
  rw [Int.natAbs_mul, e]
  congr 1
  omega

private theorem coord {a b : ℤ} {k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.natAbs.Coprime b.natAbs) (hp : a.natAbs%2 ≠ b.natAbs%2)
    (hk : k = 1 ∨ k = 2) (z : ℤ) :
    (k:ℤ) * component a b ≠ z^2 ∧ (k:ℤ) * component a b ≠ -(z^2) := by
  have hn := no_square (z := z.natAbs) (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)
      hc hp hk
  constructor <;> intro e <;> apply hn <;>
    have h := congrArg Int.natAbs e <;>
    simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, abs_component,
      Int.natAbs_pow, ← mul_assoc] using h

open Zsqrtd

/-- For a primitive non-axial pair of conjugates the sum and difference of fifth
powers are both nonsquares in the Gaussian integers. -/
public theorem conjugates (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.natAbs.Coprime b.natAbs) (hp : a.natAbs%2 ≠ b.natAbs%2)
    (u : Zsqrtd (-1)) :
    (⟨a,b⟩ : Zsqrtd (-1))^5 + ⟨a,-b⟩^5 ≠ u^2 ∧
    (⟨a,b⟩ : Zsqrtd (-1))^5 - ⟨a,-b⟩^5 ≠ u^2 := by
  obtain ⟨x,y⟩ := u
  constructor
  · intro h
    have p := congrArg Zsqrtd.re h
    have q := congrArg Zsqrtd.im h
    simp only [pow_succ, pow_zero, one_mul, re_mul, im_mul, re_add, im_add] at p q
    have e : 2*component a b = x^2-y^2 := by
      unfold component
      linear_combination p
    have hxy : x*y = 0 := by linarith only [q]
    rcases mul_eq_zero.mp hxy with rfl | rfl
    · apply (coord ha hb hc hp (k := 2) (Or.inr rfl) y).2
      simpa using e
    · apply (coord ha hb hc hp (k := 2) (Or.inr rfl) x).1
      simpa using e
  · intro h
    have p := congrArg Zsqrtd.re h
    have q := congrArg Zsqrtd.im h
    simp only [pow_succ, pow_zero, one_mul, re_mul, im_mul, sub_eq_add_neg,
      re_neg, im_neg, re_add, im_add] at p q
    have e : component b a = x*y := by
      unfold component
      linarith only [q]
    have hxy : (x-y)*(x+y) = 0 := by linarith only [p]
    have hn := coord hb ha hc.symm (Ne.symm hp) (k := 1) (Or.inl rfl) x
    rcases mul_eq_zero.mp hxy with hx | hx
    · apply hn.1
      rw [e, show y=x by omega]
      simp [pow_two]
    · apply hn.2
      rw [e, show y = -x by omega]
      simp [pow_two]


private theorem coord_odd {a b : ℤ} (hp : a.natAbs%2 ≠ b.natAbs%2) :
    component a b % 2 = a.natAbs % 2 := by
  obtain ⟨hx,hy⟩ := mod_four hp
  have h : block a.natAbs b.natAbs % 2 = 1 := by
    rcases parts a.natAbs b.natAbs with u | u <;> omega
  have g : (component a b).natAbs % 2 = a.natAbs % 2 := by
    rw [abs_component, Nat.mul_mod, h, mul_one, Nat.mod_mod]
  omega

/-- A quarter turn of the conjugate gives an odd imaginary component. -/
public theorem quarter_turn (a b : ℤ) (hp : a.natAbs%2 ≠ b.natAbs%2)
    (u : Zsqrtd (-1)) :
    (⟨a,b⟩ : Zsqrtd (-1))^5 + ⟨b,a⟩^5 ≠ u^2 ∧
    (⟨a,b⟩ : Zsqrtd (-1))^5 - ⟨b,a⟩^5 ≠ u^2 := by
  obtain ⟨x,y⟩ := u
  have ea := coord_odd hp
  have eb := coord_odd (Ne.symm hp)
  constructor
  · intro h
    have q := congrArg Zsqrtd.im h
    simp only [pow_succ, pow_zero, one_mul, re_mul, im_mul, im_add] at q
    have e : component b a + component a b = 2*(x*y) := by
      unfold component
      linear_combination q
    omega
  · intro h
    have q := congrArg Zsqrtd.im h
    simp only [pow_succ, pow_zero, one_mul, re_mul, im_mul, im_add,
      sub_eq_add_neg, im_neg] at q
    have e : component b a - component a b = 2*(x*y) := by
      unfold component
      linear_combination q
    omega

end Fifth

# A descent for conjugate fifth powers in the Gaussian integers

Let $x=a+bi$ with $a,b$ nonzero coprime integers of opposite parity. **None of the four numbers**

$$
x^5 + \bar x^5,\quad x^5 - \bar x^5,\quad
x^5 + i\bar x^5,\quad x^5 - i\bar x^5
$$

**is a Gaussian square.** The two conditions on the coordinates say exactly that $x$ and $\bar x$ are relatively prime in $\mathbb Z[i]$. A common prime divides both $2a$ and $2bi$, so it can only lie over 2. The prime $1+i$ divides $x$ exactly when the two coordinates have the same parity. In the other direction a common rational divisor of the coordinates divides both numbers.

This rules out one family in the search for [Gaussian Fermat–Catalan examples](https://mathpuzzle.com/Gaussians.html). The argument uses conjugacy throughout.

## Lean verification

[Fifth.lean](Fifth.lean) contains the proof. The Gaussian integers are represented by `Zsqrtd (-1)`. The statements `Fifth.conjugates` and `Fifth.quarter_turn` use actual fifth powers. The second uses $i\bar x=b+ai$ and $i^5=i$.

With the pinned Lean and Mathlib 4.36.0, run

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The audit reports the standard axioms of propositional extensionality, classical choice and quotient soundness.

## From components to quartics

Write $F(a,b)=a^4-10a^2b^2+5b^4$. The components of $x^5$ are $aF(a,b)$ and $bF(b,a)$. They have opposite parity, so the two quarter-turn sums have odd imaginary part. Every Gaussian square has even imaginary part.

A real Gaussian square is an ordinary square or its negative. A purely imaginary Gaussian square has imaginary part equal to twice an ordinary square up to sign. Thus the other two cases ask whether

$$k|aF(a,b)|=z^2,\qquad k\in\{1,2\},$$

possibly with the coordinates interchanged. It suffices to use positive $a,b$. The odd integer $|F|$ has greatest common divisor with $ka$ dividing 5, so it is a square or five times a square. The sign of $F$ must be positive because $F\equiv1\pmod4$.

The first possibility gives the next equation with $h=1$ and $(c,d)=(a,b)$. For $F=5w^2$, first write $a=5a'$ and divide by 5. This gives $h=5$ and $(c,d)=(b,a')$.

## The descent

Suppose $c,d$ are coprime, $d>0$, $h\in\{1,5\}$ and

$$w^2=c^4-10hc^2d^2+5h^2d^4.$$

Look at squares modulo 16. We must have $c$ odd and $d$ even. Also $5\nmid c$, since otherwise the right side has valuation 1 or 3 at 5.

Set $s=|c^2-5hd^2|$. Then $s^2-w^2=4(5h^2)d^4$, and $s$ is coprime to $5d$. The positive integers $(s-w)/2$ and $(s+w)/2$ are coprime because their sum is coprime to their product. Up to exchange they have the form $r^4$ and $5h^2 t^4$ with $rt=d$, $\gcd(r,t)=1$ and $5\nmid r$. Their sum is 1 modulo 4, which forces $s=c^2-5hd^2$. Hence

$$c^2=r^4+5hr^2t^2+5h^2t^4.$$

If $t$ is even set $(A,B,W)=(r,t/2,c)$. If $t$ is odd set $(A,B,W)=(2r,t,4c)$. Either way $0<B<d$ since in the second case $r$ is even. Now

$$(A^2+10hB^2)^2-W^2=4(5h^2)B^4.$$

The first base is again coprime to $5B$. The same splitting gives $qv=B$ with $\gcd(q,v)=1$ and

$$A^2=q^4-10h q^2v^2+5h^2v^4.$$

This returns to the original equation with $0<v<d$, completing the descent.

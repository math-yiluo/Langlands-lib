# Frobenius data for a diagonal pencil

For a finite extension \(K/k\) of finite fields write \(q=|k|\),
\(d=[K:k]\) and \(F(t)=t^q\). Consider the homogeneous equations
\[
  z_\sigma^n=x^n+\sigma(a)y^n,\qquad \sigma\in\operatorname{Gal}(K/k).
\]
They suggest a cyclic action multiplying each \(z_\sigma\) by
\(\sigma(\zeta)\) for a primitive \(n\)-th root of unity \(\zeta\).
The coefficient \(a\) should have distinct nonzero conjugates. At \((1,0)\)
we may take all coordinates \(z_\sigma=1\). At \((0,1)\) we want arithmetic
Frobenius to act by the specified generator, accounting for its permutation
of the indices.

`DiagonalPencil` packages the two coefficients \(a,\zeta\) and a tuple
\(z_\sigma\in K\) at \((0,1)\) with
\[
  z_\sigma^n=\sigma(a),\qquad F(z_\sigma)=(F\sigma)(\zeta)z_{F\sigma}.
\]
This is a finite-field construction motivated by prescribing two fibres of
a cyclic cover. It makes no assertions about a scheme or its quotient.

`DiagonalPencil.nonempty` assumes \(n>0\), \(n\mid d\) and \(n\mid q^d-1\).
Choose a generator \(\beta\) of \(K^\times\), put \(a=\beta^n\) and take
\(\zeta=\beta^{(q^d-1)/n}\). If a nonidentity automorphism fixes \(a\),
then it or its inverse is \(F^i\) with \(0<i\le j=d-i\). This would give
\(q^d-1\mid n(q^i-1)\). But
\[
  n\le d\le 2j\le 2^j\le q^j,
\]
where the third inequality follows by induction. Thus \(n(q^i-1)>0\)
and \(n(q^i-1)<q^d-1\), since \(q^j>1\). This proves separation without
any lower bound on \(q\) in terms of \(n\).

Write \(\sigma=F^{i_\sigma}\) and put
\(z_\sigma=\sigma(\beta/\zeta^{i_\sigma})\).
Since \(n\mid d\), the exponent \(i_{F\sigma}\) is congruent to
\(i_\sigma+1\) modulo \(n\). Substitution proves both identities.

Finally `DiagonalPencil.exists_extension` takes \(d=\varphi(n)n\) for
any positive \(n\) prime to the characteristic. Euler's theorem gives
\(n\mid q^d-1\), so the preceding construction applies.

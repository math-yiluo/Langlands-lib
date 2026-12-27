# The central value of real elliptic transfer

For \(x^2=1\) let \(D_x^\epsilon\) be the cone integral `Cone.eval`
from `RealCone`. The module defines the complex linear form `Cone.form`
by integration and `Cone.signed` by \(D_x=D_x^+-D_x^-\), with sign
measured by the antisymmetric matrix coordinate. Integrability from
`Cone.integrable` justifies addition under each integral.

For a real nonsquare \(d\), group Haar measure \(\mu\), torus measure
\(dt\), pinning scale \(t\in\mathbb R^\times\) and scalar \(L\), set

\[
 C(L)=
 \frac{\mathrm{normWeight}_d(t)\,L\,2\sqrt{-d}\,
        \mathrm{RealPlane.scale}(\mu,d)}
      {dt(T_d)} .
\]

`Cone.factor` uses `dt.real Set.univ` in the denominator, with Lean's
total division convention. The measure interpretation below takes \(dt\)
Haar. Then \(C(L)\ne 0\) whenever \(L\ne 0\), by the positivity of the
two measure factors and the square identity for the norm weight.

`testTransfer_central` proves that at \(z=x+0\sqrt d\) the ordinary
transfer of \(f\) is \(C(L)D_x(f)\). In `realTransfer_central` the
additive character has parameter \(a\in\mathbb R^\times\), so
`realLambda_eq` gives \(L=\mathrm{normWeight}_d(a)i\). Both signs and
the scalar come directly from `RealSheets.transferPlane`. Extend the
test in matrix coordinates, use `testTransfer_eq`, apply `integral_eq_sub`
at the endpoint, and use `eval_restrict` to return to the group.

## Varying the two signed integrals

`exists_signed_fixed_regular` starts with a group test \(f_0\) and any
function \(v:\mathbb R\to\mathbb C\). It produces one group test \(f\)
with `SameRealRegularIntegrals` as \(f_0\) and \(D_x(f)=v(x)\) at every
central torus point. The fixed quantities are the regular elliptic stable
sums and the regular split orbital integrals as defined in `RealStability`.

Take character parameter and pinning scale one. On the compact torus use
the smooth function

\[
 z\longmapsto C(\mathrm{realLambda}(1))
 \left(\frac{v(1)+v(-1)}2+
 \frac{v(1)-v(-1)}2\operatorname{Re}z\right).
\]

It is invariant under inversion. `exists_realTransfer_fixed_regular_iff`
realizes it with the prescribed regular stable integrals. The central
value formula and cancellation of the nonzero scalar give the result
at both endpoints. No smoothness or continuity of \(v\) is needed.

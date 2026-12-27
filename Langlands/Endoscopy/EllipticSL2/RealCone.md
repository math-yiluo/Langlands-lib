# One-sided elliptic orbital limits on real SL₂

Write \(z=a+b\sqrt d\) in the norm-one torus, with \(d<0\). As \(z\)
approaches \(z_0=a_0\) with \(b=0\) at the endpoint, \(a_0^2=1\).
For \(\epsilon^2=1\) and \(y=(x,v)\), put \(r=\sqrt{x^2+v^2}\). The
parametrization `RealSheets.Cone.point` is

\[
 P_\epsilon(y)=
 \begin{pmatrix}a_0+x&v+\epsilon r\\v-\epsilon r&a_0-x\end{pmatrix}.
\]

It has determinant one, its difference from \(a_0 I\) has square zero,
and its `matrixCoords` are \(((a_0,\epsilon r),y)\). Thus the sign
refers to the antisymmetric coordinate, with both signs giving the same
vertex at zero. `Cone.eval` integrates \(g(P_\epsilon(y))\,dx\,dv/r\).
The inverse at zero is interpreted as zero and the vertex has measure zero.

`Cone.tendsto_groupOrbit` proves, for a `groupTests` function \(g\) and
Haar measure \(\mu\) on the real group, that along \(\epsilon b>0\)

\[
 |b|\,\mathrm{groupOrbit}_\mu(g,\mathrm{embed}_d(z))
 \longrightarrow
 \mathrm{RealPlane.scale}(\mu,d)\,\mathrm{Cone.eval}_{a_0,\epsilon}(g).
\]

The scale is the one in `RealSheets.groupOrbit_sheet` from `RealOrbit`.
The measure in
`Cone.eval` is specified by the displayed parametrization. No separate
identification with a quotient Haar measure on a unipotent orbit is used.

## Derivation

This is a specialization at the singular parameter of the two ordinary
sheets in `RealSheets`. For a continuous compactly supported ambient
function \(F\) and \(d\leq 0\), their height
\(\sqrt{x^2+v^2-db^2}\) dominates the product norm of \(y\).
Off zero each integrand is bounded by \(C/\|y\|\) on the compact
projection of the support of \(F\), and vanishes elsewhere. This bound
is integrable because the singular exponent is one in dimension two.
`sheet_integrable_all` and `continuous_sheet_integral` follow by domination.
For smooth \(F\), the divided difference identity `smul_density` away
from zero gives `integral_eq_sub` by subtraction under the integral.

Extend \(g\) in matrix coordinates using `exists_extension`.
`sheet_zero` and `eval_restrict` then identify the endpoint integral
without dependence on the extension and give integrability of the cone
test. Compose continuity with `coords_continuous`. On the indicated side
`groupOrbit_sheet` applies and multiplication by \(|b|\) cancels its
inverse factor, giving the stated limit.

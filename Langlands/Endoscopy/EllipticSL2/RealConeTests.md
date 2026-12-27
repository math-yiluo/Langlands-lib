# Independent cone integrals on real SL₂

`Cone.Index` records the half-trace \(x\) and sign \(\epsilon\), both
in \(\{1,-1\}\). `Cone.values` sends a smooth compactly supported group
test to its four `Cone.form` values. `values_surjective` proves that
these values can be prescribed independently when the test is unrestricted.

The proof uses the matrix coordinates of `RealOrbit` and the parametrization
of `RealCone`. For a chosen index, write the coordinates as
\(((a,w),y)\) and take a nonnegative smooth bump \(\varphi\) supported
in \(xa>0,\ \epsilon w>0\), equal to one at
\(((x,\epsilon),(1,0))\). Mathlib's `exists_contDiff_tsupport_subset`
gives such a function of compact support. Restrict
\(\epsilon w\varphi\) to the group.

On the chosen cone \(w=\epsilon r(y)\), so the factor \(\epsilon w\)
cancels the density \(1/r(y)\) away from the null singleton \(y=0\).
The remaining integrand is continuous and has compact support in the
projection of the support of \(\varphi\). Its integral is strictly positive
since it is nonnegative and equals one at \((1,0)\).
On each other cone the support inequalities cannot both hold. Dividing
by the nonzero integral gives `exists_isolating`, a test with value one
in the chosen coordinate and zero in the others. A finite linear
combination of these tests realizes the prescribed values.

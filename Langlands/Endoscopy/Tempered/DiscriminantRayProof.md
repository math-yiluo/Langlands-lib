# Discriminant weights on square rays

`Langlands.Endoscopy.Tempered.discriminantRay` proves
`DiscriminantRayStatement`. For each index and exponent supplied by the
simultaneous square shifts, the normalized dilates are exactly the two
shifted rows. Thus `CommonRay` holds with common scalar \(1\). The
calculation works for any unit \(s\), including those with \(|s|<1\).

## Scaling the weight

For \(c\ne 0\), an endomorphism \(A\) and \(cA\) have the same kernel.
The identity on the ambient space induces an equivalence of their
quotients. Under this equivalence the map induced by \(cA\) is conjugate
to \(c\) times the map induced by \(A\). By `LinearMap.det_conj` and
`LinearMap.det_smul`, `detModuloKernel` therefore gains a factor of
\(c^d\), where \(d\) is the dimension of the quotient.

Apply this to \(A=\operatorname{ad}x\) and \(c=a^2\). Linearity of the
adjoint map and the definition of `lieDiscriminant` give
\[
 D(a^2x)=(a^2)^d D(x),\qquad
 \sqrt{|D(a^2x)|}=|a|^d\sqrt{|D(x)|}.
\]
Here `HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue`
identifies the residue-normalized absolute value with the Haar modulus
used by `dilationRadius`. Since `OrbitRow.SquareShift` gives the same
residual factor \(w\) in the two weights, the shifted weight is \(|a|^d\)
times the original weight, even when the discriminant vanishes.

## Comparing the integrals

Set \(a=s^n\). For a pair of corresponding terms \(T,U\), the hypothesis
`U.quotientMeasure = T.quotientMeasure` identifies the stabilizers,
measurable spaces and measures together. The proof writes each
`orbitFunction` using a representative \(g\) of the integration coset.
This agrees pointwise with the quotient function because the chosen
representative projects to the given coset. The two integrals can then
be compared over the same quotient with the same measure.

The test in `OrbitRow.ray` uses `scalarDilation` at \(((s^2)^n)^{-1}\),
so its value on the orbit of \(x=T.x\) is
\[
 \phi(s^{2n}\cdot(g^{-1}\cdot x))
 =\phi(g^{-1}\cdot(a^2\cdot x))
 =\phi(g^{-1}\cdot U.x).
\]
The first equality uses commutation of the group and scalar actions.
This gives the integral of the original test at the shifted term.
Multiplying by the weight and the ray factor \((|s|^d)^n=|a|^d\) gives
exactly the weighted contribution of \(U\). Reindexing the finite sum by
the given bijection proves the row identity. Applying it in dimensions
\(d\) and \(d'\) at the same index \(q\) gives both required equalities
for every sufficiently large \(n\).

# Triangular action of the root subgroup

`Langlands.Ngo.rootTranslation` proves `RootTranslationStatement`.
Choose the split root subgroup \(x\colon\mathbb G_a\to G\) for \(\alpha\)
using `splitRootSubgroup`. It is equivariant for the torus with weight
\(\alpha\), and its differential has image the entire root space
\(\mathfrak g_\alpha\). Lift \(w\) to a tangent vector of the additive
line, represented in dual numbers by \(s=\epsilon b\): the reduction of
this point is zero since it lies in the identity kernel. Likewise the
value of \(\alpha\) at the dual number point \(\xi\) is
\(u=1+\epsilon a\), and \(a\ne 0\) by hypothesis.

Set \(c=-b/a\in k\). The equation \(s+uc=c\) in the dual numbers,
additivity of \(x\), and torus equivariance give
\[
 x(s)\,\xi x(c)\xi^{-1}=x(c),
\]
where the torus point is viewed in \(G\). Rearranging gives
\(x(c)\,\xi\,x(c)^{-1}=x(s)\,\xi\), which is the required adjoint
translate by \(g=x(c)\), since multiplication in the identity kernel
represents addition of Lie vectors.

For the triangularity, use the finite Lie coordinates, in which the
adjoint action is a matrix representation. Naturality of the coordinates
identifies the torus weight condition on all affine tests with the
representation weight condition. Restrict the representation to \(x\)
and use `linearFunctional_affineAction_eq_sum` with the identity linear
functional on the field: the action of \(x(c)\) on a vector is a finite
sum \(\sum_m c^m D_m v\) of divided-power coefficients. Subtracting the
value at \(c=0\) cancels the constant coefficient. The coefficient of
degree \(m>0\) applied to a vector of weight \(\beta\) has weight
\(\beta+m\alpha\) by
`dividedPower_mem_representationWeightSpace_of_equivariant`. Transporting
the resulting finite sum back to Lie vectors proves the asserted
inclusion for the same element \(g=x(c)\) and every \(\beta\). No
hypothesis on the characteristic is used.

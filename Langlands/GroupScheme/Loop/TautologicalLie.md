# The tautological Lie element of a stabilizer

Ngô uses the inclusion \(\gamma_0\in\operatorname{Lie}(I_{\gamma_0})\)
in Lemma 3.5.3 of *Le lemme fondamental pour les algèbres de Lie*,
p. 44. Here the vector may vary in a family.

For a Lie chart, `SelfCentralizing` says that the infinitesimal group
element corresponding to any vector fixes the constant lift of the
vector. It suffices to check this for the identity map of the vector
scheme, by naturality. It is preserved by base change, as can be checked
by the projection on thickened tests. If a subgroup represents the
stabilizer of a section on all tests, this property gives a lift of
the corresponding infinitesimal element to that subgroup. Monicity
ensures that the lift reduces to the identity.

`exists_selfCentralizing` produces such a chart on the Lie scheme of an
affine group locally of finite type over a field, for any action
representing the adjoint action. `ofVector` transports the relative
Lie coordinates along the equivariant isomorphism supplied by
`Lie.relativeVectorAffine`.

The calculation extends the matrix argument of
`Lie.mem_elementCentralizerLie_self` to arbitrary coefficient algebras
over the field. A closed linear embedding gives an injection on Lie
kernels. In matrices, \(1+\epsilon M\) fixes the constant lift of \(M\)
under conjugation. Naturality of the tangent matrix identifies the two
constant lifts. The affine thickening isomorphism and the point formula
for the adjoint action give the required equality on the affine test.
Taking the test algebra to be the coordinate ring of the Lie scheme
gives the identity case.

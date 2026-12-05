# The normalized Harris determinant on complex Lie sections

`complexSectionRingEquiv` identifies the global sections of the complex
point `ComplexBase` with `ℂ` through the affine global-sections
isomorphism. `complexFieldLieAction p X i` is the Library's
`fieldLieAction` of a rational action `i` on an abelian scheme `X` over the
complex point. It acts on the actual Lie sections `FieldLie ℂ X`, with complex
scalars acting through the same isomorphism.

`map_lieRationalSectionDeterminant_complex` compares the section
determinant of a Lie chart on the top open with the homogeneous determinant
`rationalActionDeterminant` of the complex Lie action. Changing the scalar
ring of the chart basis by `Basis.mapCoeffs` gives a complex basis of the
same sections. In this basis the matrices of the rational action are the
images of the chart matrices, and `map_polynomial_of_toMatrix` applies.

`complexSectionRingEquiv_secHom` states that the section map of the point
`Spec.map` of the distinguished embedding, followed by this identification,
is the distinguished embedding. The Library's
`distinguishedEmbedding_harrisTaylorReflexToCM` says that the Harris–Taylor
map from the reflex field realizes complex conjugation of the original
reflex inclusion at the distinguished embedding. Hence
`map_harrisTaylorDeterminant_complex` gives the conjugated coefficients of
the original Kottwitz determinant for the normalized reflex determinant.

`harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_iff` shows that
the Library's full normalized condition
`HarrisTaylorCMFullAlgebraLieDeterminantCondition` at the distinguished
complex point holds exactly when, for every finite family, the homogeneous
determinant of the complex Lie action is the complex conjugate of the
Kottwitz determinant. Every Lie chart of the complex point is on the top
open or on the empty open. The test on a smaller open follows by
restriction from the open of the chart, and the empty open has a
subsingleton section ring.

`harrisKottwitzRationalLieAction` is the action of the rational algebra on
the original Kottwitz Hodge module.
`harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_charpoly_iff`
states the same condition through characteristic polynomials. The complex
Lie characteristic polynomial of each element is the complex conjugate of
`kottwitzHodgeCharpoly`. The comparison of the two forms is
`rationalActionDeterminant_eq_map_of_charpoly` and its converse.

The determinant condition is the Kottwitz condition of R. E. Kottwitz,
*Points on some Shimura varieties over finite fields*, §5, printed pp. 389–390. Its
normalization by the Harris–Taylor reflex map follows M. Harris and
R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
§III.1.

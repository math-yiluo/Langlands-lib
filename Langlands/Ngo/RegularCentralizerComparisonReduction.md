# The split regular centralizer comparison

`Langlands.Ngo.regularCentralizerComparison` proves
`RegularCentralizerComparisonStatement`, the split comparison of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §2.1, pp. 29–30,
Lemma 2.1.1. As in the paragraph following the lemma, the proof fixes
$J=\epsilon^* I$ for the given Kostant section. Uniqueness refers to
the homomorphism extending the conjugation formula on the regular open.

`regularCentralizerComparison_of_inputs` isolates four ingredients.
`regularOrbit` supplies the smooth orbit covering the regular open.
`lieRegularStatement` supplies the codimension bound on its complement.
`lieRegularSemisimpleProof` and `toralCentralizer` give commutativity
of stabilizers on geometric regular semisimple points.

The proof identifies the symmetric algebra of the cotangent space at the
identity with a polynomial ring using a basis. Smoothness of the group
gives finite dimensionality, so the Lie scheme is noetherian, integral
and normal. The same polynomial description makes the toral algebra a
domain. The invariant subalgebra is therefore a domain too.

`rootDiscriminant_ne_zero_of_goodCharacteristic` handles the discriminant
one root at a time. Given a root, the support of the base is nonempty.
A simple root has height one, so the characteristic bound makes $2$
nonzero. Evaluating the linear form of the given root at its coroot gives
$2$. This proves nonvanishing of each factor and hence of the product.
For an empty root system there are no factors to check.

Take the spectrum of an algebraic closure of the fraction field of the
invariant ring. Injectivity of the ring map implies schematic dominance,
and the discriminant becomes a unit. The regular orbit hypothesis gives
smoothness of the section stabilizer $J$. At the chosen geometric point
its rational points embed into the ambient group and fix the vector
obtained by applying the section. The regular semisimple orbit description
and the toral centralizer statement give commutativity of these points.
Smoothness and affineness over an algebraically closed field then give
commutativity of the geometric fibre as a group scheme.

The orbit map to the regular open is quasi-compact since the source
is affine over the field and the target is separated. The proof applies
`sectionStabilizerComparison` to obtain smoothness and commutativity on
both bases, and `sectionStabilizerExtension` for the unique homomorphism.
The codimension-three bound from `LieRegularStatement` implies the
codimension-two hypothesis of the extension theorem.

The smooth section orbit has open image. Its source is nonempty since
the Lie scheme maps to it by the identity element of the group and the
characteristic map. Integrality of the Lie scheme therefore makes this
orbit schematically dense. Smoothness supplies the flatness hypotheses
of `sectionExtensionEquivariance`, which gives equivariance everywhere.

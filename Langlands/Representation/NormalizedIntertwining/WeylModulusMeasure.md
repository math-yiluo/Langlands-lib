# Inverse Levi conjugation on the Weyl radical measures

The source and target parabolics have the same ambient Levi. The homomorphism
`targetLeviModulus` takes an element of this Levi, reorders its blocks in the
target order and applies the standard upper block modulus in that order.
The continuous Levi equivalence and the continuity of the standard modulus
give continuity of this homomorphism. If the ambient Levi element belongs to
the maximal compact subgroup, conjugation by the Weyl representative preserves
that membership. Each reordered block then lies in its own integral general
linear group, where the normalized determinant norm is one.

For a Borel additive Haar measure on the scalar field,
`lintegral_forwardRadical_conj` gives the effect of inverse Levi conjugation
on integrals of measurable extended nonnegative functions along the forward
radical coordinates. The proof groups the scalar entries into rectangular
blocks and intertwines the ambient conjugation with the action on these
blocks. The rectangular Haar scaling formula for the inverse action gives
one `orderedBlockModulus` factor for each selected pair. Finite product
pushforward gives the factor `forwardInversionModulus`.

The target radical formula `lintegral_targetRadical_conj` uses the Borel
measurable structures on the field, the radicals and the ambient group.
It applies the standard radical modulus formula to the inverse of the
reordered Levi element, using the scalar entry Haar measure. Weyl conjugation
intertwines this inverse action with inverse conjugation by the original Levi
element. The ambient pushforward formula transfers the scaling equality to
the target radical with any extended nonnegative scalar multiplier.

## Provenance

These are consequences of the rectangular Haar scaling theorem, the standard
radical modulus theorem and the Weyl coordinate transport in the Library.

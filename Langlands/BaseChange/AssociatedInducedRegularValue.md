# Regular values of associated twisted inductions

`exists_associatedInducedRegularValue` gives a common local twisted character
value for the normalized induction of irreducible admissible σ-pairs in the
blocks of a standard Levi and the normalized induction of their Weyl transport.
The point belongs to the σ-regular set of the ambient general linear group.

The proof chooses a regular norm and a finite Levi class system for it. Each
class has a σ-conjugate representative with exact block norms. These norms
are regular in each block, so `twistedCharacterRegularValues` provides local
values at the block representatives. Transporting the representative and the
coefficient action by the same permutation preserves the local block value.
The value of the Levi tensor at a representative is the product of the block
values, by `hasTwistedCharacterValue_external` (module
`Langlands.BaseChange.ExternalTensorTwistedCharacter`) applied componentwise,
and the bijection of block indices preserves this product.

The two applications of `twistedInducedCharacterFormula` use class systems
indexed by the same finite set. Permutation conjugation preserves each
relative discriminant, so the two character formulas have equal summands.
The induced formula is the twisted case of Henniart–Lemaire, *Changement de
base et induction automorphe pour GL(n) en caractéristique non nulle* (2011),
II.4.5 (3).

# Central characters in genuine multisegment classification

`coveredLeviBlockPowerCentralCharacter` is the character on the intersection of the ambient
centre and the determinant-power Levi that acts on the restricted block tensor. The factors are
irreducible. The ambient and block cocycles have the stated torus normalization for the pairing,
and the pairing is skew with the power subgroup as its radical. Over the complex numbers the
block tensor has nonzero carrier, since every factor does. This gives uniqueness of each scalar
and turns the scalar action into a homomorphism to the complex units.

`coveredLeviBlockPowerCentralCharacter_compatible_iff` identifies the compatible characters of
the ambient centre with the extensions of this character. The ambient centre is abelian, so its
subgroup character extends to the centre by divisibility of the complex units.
`exists_compatible_coveredLeviBlockPowerTensor` gives the resulting compatibility witness for
a supplied block comparison. This is the character extension in Kaplan, Lapid, and Zou,
§4.2, (4.7) and Remark 4.8, p. 1065. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

For a multisegment, `KPMultisegmentOrdering.cuspidalFactor_isIrreducible` uses invariance of
irreducibility under a real determinant twist of the irreducible cuspidal base.
`KPMultisegmentOrdering.exists_isCompatible_of_comparison` applies the extension to the
cuspidal refinement of a nonempty multisegment with a supplied block comparison and
the torus formulas for the cocycle family. At any rank,
`exists_centralCharacter_of_irreducible_genuine` applies the central-character theorem for
irreducible smooth representations of the locally split cover to the underlying smooth object.

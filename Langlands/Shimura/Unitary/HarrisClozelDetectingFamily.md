# Combining detecting pairs

`DetectingFamily` assigns one `DetectingPair` to every finite place of the real subfield. Its `division` and `unitary` functions are Schwartz–Bruhat functions. Local constancy and compact support come from the matching condition on the corresponding pair.

## Origin and proof

`combineDivisionTests_apply` identifies each CM test with the test of the pair at the place below it. Therefore the product over the fibre is unchanged, so the very same local factor and witness still give `DetectsProduct`. The theorem `isMatchingFiniteFamily_combineDivisionTests` gives `matching` for every finite set of rational places. The component identity also gives `regular` from `AuxiliaryRegularPlace.RegularAt`.

Given local existence everywhere, `exists_prescribed` updates a choice of pairs at two distinct places of the real subfield. The resulting family has the prescribed CM component at the first and retains the required regularity at the second.

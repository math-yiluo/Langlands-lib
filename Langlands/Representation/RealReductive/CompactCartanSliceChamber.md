# Chamber independence and Weyl invariance of the compact Cartan central character

`CompactCartanSliceBasis.toWeightBasis` uses the complexifications of the real
root labels as the weights of the basis in the exponential chart. Its sum of
positive weights divided by two is the complexification of \(\rho_\Delta\).

`compactCartanCentralCharacter_eq_of_positiveSystems` identifies the compact
Cartan central characters constructed from any two positive systems at the same
shifted parameter. The chamber independence of the shifted
Verma scalar in `CartanVermaCenter` therefore applies to the two compact Cartan
central characters through `highestWeightVermaCentralCharacter_cartanSlice`.

`compactCartanCentralCharacter_cartanConjForms` applies this comparison to a
Cartan normalizer element of an inner-type group. Conjugation of the
highest-weight witness preserves the central action while transporting both
the parameter and the positive system. Chamber independence then returns the
new parameter to the original positive system.

# The determinant of a dynamic centralizer on `Lie U`, restricted to a split torus

Module `Langlands.GroupScheme.Dynamic.CentralizerDeterminantRestriction`.

## Setting

`k` is a field and `G` an affine group scheme locally of finite type over `k`. Let `χ` be a
cocharacter of `G`, with representatives `iZ : Z ⟶ G` of the centralizer `Z(χ)` (with `Z`
affine) and `iU : U ⟶ G` of the unipotent subgroup `U(χ)` (with `U → Spec k` affine), and let
`c` be finite coordinates on `Lie U`. Then `Z` acts on `Lie U` by conjugation
(`centralizerAdjointAction hZ hU`), with determinant character
`δ_U = (centralizerAdjointAction hZ hU).determinantCharacter c`.

## Result

`centralizerDeterminantCharacter_restrict`: let `S` be a split torus, `s : S ⟶ Z` a homomorphism
and `j` a cocharacter of `S` with `j ≫ s ≫ iZ = χ`. Then, in the character lattice of `S`,

`δ_U|_S = ∑_{⟨α, j⟩ > 0} dim 𝔤_α · α`,

the sum (a `finsum`) running over the characters `α` of `S` with positive pairing against `j`,
where `𝔤_α` is the `α`-weight space of `S` acting on `Lie G` through `s ≫ iZ`.

This is the familiar description of the modular character of a parabolic subgroup on a torus
of its Levi factor: `Lie U(χ)` is the sum of the weight spaces of `Lie G` on which `χ` acts with
positive weight, and the determinant on a sum of weight spaces is the sum of the weights counted
with multiplicity.

## Proof

After substituting `χ = j ≫ s ≫ iZ`, the Library theorem
`characterRestrict_centralizerAdjointDeterminant` (module
`Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityReduction`) identifies the
restriction with `positiveWeightCharacter (s ≫ iZ) j`. Unfolding that definition, transporting
the `finsum` through the additive equivalence `rationalCharacters.equivCharacterLattice S`
(`AddEquiv.map_finsum`), and rewriting the inner conditional `finsum` as an `if`
(`finsum_eq_if`), the two sides agree term by term.

# Proof of the canonical comparison with the fixed Weil restriction (split case)

Module: `Langlands.Ngo.CameralComparisonProof`.

`Langlands.Ngo.cameralComparison` proves `CameralComparisonStatement`
(module `Langlands.Ngo.CameralComparison`). This is Ngô, *Le lemme fondamental pour les algèbres de
Lie*, 2.4.2, for a split pinned group over a field of good characteristic. The statement is:
there is a unique homomorphism of group functors `j` from the regular centralizer
`J = regularCentralizer b ε` to the fixed Weil restriction `Cameral.fixed k p.rootDatum`
satisfying the normalization `Cameral.IsComparison`, and `j` is an isomorphism on the regular
locus (`Cameral.IsRegularIso`).

The proof does not follow Ngô's argument. It builds the comparison from the universal point of
`J`. The character values of its toral part, defined after inverting the root discriminant,
are integral by group-like integrality over the flat toral cover (module
`Langlands.Algebra.GroupLikeIntegrality`, used in `Langlands.Ngo.CameralCharacterValues`).

## Existence

`CameralValues.exists_isComparison hc hb hχ hε` constructs `j`.

1. Let `O = Lie.coordinateAlgebra J`, the coordinate algebra of `J` over `R`, viewed as a
   `k`-algebra through `k → R`. It is flat over `R`
   (`flat_coordinateAlgebra_regularCentralizer`, module `Langlands.Ngo.RegularCentralizerFlat`).
2. The universal point `Cameral.univ J ∈ J(O)` maps to `a ∈ G(O)`, which fixes the value of the
   section (`Cameral.exists_jPoint_iff`). Under the comultiplication
   `Cameral.pointComul J : O → O ⊗[R] O`, `a` becomes the product of its images under the two
   inclusions. This follows from `Cameral.map_pointComul`, `Cameral.jPoint_map` and the
   multiplicativity of `Cameral.jPoint`.
3. `exists_fixed` (module `Langlands.Ngo.CameralFixedValues`) gives a point `u` of the fixed
   Weil restriction over `O`. It lifts the character values of the toral part of `a` and is
   group-like for the comultiplication.
4. `Cameral.exists_of_univ` (module `Langlands.Ngo.CameralYoneda`) turns `u` into a
   homomorphism of group functors `j`. It sends `a' ∈ J(A)` to the image of `u` under the
   coordinate map of `a'`.
5. Each `a'` is the image of the universal point under its coordinate map
   (`Cameral.map_univ`). So `isComparison_of_values` (module
   `Langlands.Ngo.CameralFixedComparison`) shows that `j` satisfies `Cameral.IsComparison`.

## Uniqueness and the regular locus

`Cameral.IsComparison.unique_regularIso` (module `Langlands.Ngo.CameralComparisonRegular`)
shows that a comparison satisfying `Cameral.IsComparison` is unique and is an isomorphism on
the regular locus. `cameralComparison` combines it with the existence above.

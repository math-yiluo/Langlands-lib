# Commuting automorphisms and changes of chart on specialization cones

A *chart* here is a pair `i : S ⟶ T`, `j : G ⟶ T` of scheme morphisms. Its cone
triangle is `derivedConeTriangle (genUnit Λ i j)`, the derived cone of the unit
`i^* ⟶ i^* Rj_* j^*` for a commutative condensed coefficient ring `Λ`.
`Langlands.Correspondence.Laumon.ChartConeChange` attaches to a map of charts
`(bT, bS, bG)` the exchange `chartChangeExchange` of their cone triangles.
`FunctorialCone.exchangeAct₂` of
`Langlands.CategoryTheory.FunctorialConeExchangeChange` turns such an
exchange and a map of inputs into a map of the third vertices. This file
proves that the actions of self-maps of two charts commute with a change of
chart between them.

- `comp_map_comp_eq_comp_comp_aux` is a pasting lemma in a category with an
  endofunctor `F`, with morphisms in place of the composition isomorphisms
  used below.
- `leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence`: take a
  commutative square `p₁ ≫ bX = bT ≫ p₀` and endomorphisms `s₀`, `s₁` with
  `s₀ ≫ p₀ = p₀`, `s₁ ≫ p₁ = p₁` and `s₁ ≫ bT = bT ≫ s₀ = g`. The two
  composite identifications `L(g)^* L(p₀)^* B ⟶ L(p₁)^* L(bX)^* B`, built
  from `leftDerivedUpperStarCompOfEq` and the pullback square comparison
  `pullbackSquareComparison`, agree. The proof writes the square comparison
  through `leftDerivedUpperStarCompOfEq` (`pullbackSquareComparison_hom_app`)
  and pastes the associativity relations of these isomorphisms by
  `comp_map_comp_eq_comp_comp_aux`.
- `exchangeAct₂_chartChangeExchange_comm_of_coherence`: let `(bT, bS, bG)`
  map the squares of the chart `(i₁, j₁)` to those of `(i₀, j₀)`. Let
  `(aTᵢ, aSᵢ, aGᵢ)` map the squares of `(iᵢ, jᵢ)` to themselves, with
  `a₁ ≫ b = b ≫ a₀ = g` componentwise. Take inputs `B₀`, `B₁` on the total
  spaces with maps `u₀ : L(aT₀)^* B₀ ⟶ B₀`, `u₁ : L(aT₁)^* B₁ ⟶ B₁` and
  `v : L(bT)^* B₀ ⟶ B₁` whose two composites `L(gT)^* B₀ ⟶ B₁` agree. Then
  the map of third vertices of the change of chart at `(B₀, v)` intertwines
  those of the two self-maps at `(B₀, u₀)` and `(B₁, u₁)`, up to the
  identifications of `L(gS)^*`. Both sides equal the map of third vertices of
  the direct change of chart along `g`. This follows from the composition
  law `FunctorialCone.exchangeAct₂_comp` and the composition law
  `chartChangeExchange_comp_hom₃` of `ChartConeChange`.
- `exchangeAct₂_chartChangeExchange_comm` is the case where the inputs come
  from `X₀` and `X₁` through `pᵢ : Tᵢ ⟶ Xᵢ` with `aTᵢ ≫ pᵢ = pᵢ`, and from a
  square `p₁ ≫ bX = bT ≫ p₀`. The input maps are the identifications
  `leftDerivedUpperStarCompOfEq` and the pullback square comparison. Their
  coherence is the lemma above.

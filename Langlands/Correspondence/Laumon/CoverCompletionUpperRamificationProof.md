# Proof that the upper ramification groups at a point of a cover agree in both completions

Module `Langlands.Correspondence.Laumon.CoverCompletionUpperRamificationProof`, namespace
`Langlands.Henniart.Laumon`.

The theorem

```lean
theorem Langlands.Henniart.Laumon.coverCompletionUpperRamification :
    CoverCompletionUpperRamificationStatement.{u}
```

proves `Langlands.Henniart.Laumon.CoverCompletionUpperRamificationStatement` of
`Langlands.Correspondence.Laumon.CoverCompletionUpperRamification` in universe `u`.
It depends on `propext`, `Classical.choice` and `Quot.sound` only.

## The mathematics

Let `f : Y → X`, `τ : K(Y)^sep ≃ K(X)^sep`, the completion choice `cx` at `x` with Laurent
series field `F = κ((t))`, `s ∈ Gal(K(X)^sep/K(X))` and the completion choice `c` at `y` with
Laurent series field `κ_c((t))` be as in the statement, so that the valuations
`a ↦ v_x(s (τ a))` and `v_c` of `K(Y)^sep` have the same valuation ring. Let
`E = pointCoverCompletionField cx τ s = F(ι(s(τ(K(Y)))))`, a finite extension of `F` inside
`F^sep`, with its local-field structure `localTopologicalData F E`.

The decomposition field `K_c` of the place of `c` embeds densely in `E` and `κ_c((t))` with
the same valuation relation. Uniqueness of completions gives an isomorphism of valued fields
extending the identity of `K_c`, and this isomorphism extends to the separable closures.
The upper ramification filtration of a local field is defined from its valuation
alone (Serre, *Local Fields*, IV §3, printed pp. 73–76). So the two identifications of
absolute Galois groups with the decomposition group of `c` carry the upper groups `G^v` of `E`
and of `κ_c((t))` onto the same subgroups of `Gal(K(Y)^sep/K(Y))` for every real `v`.

## Route of the Lean proof

1. **Decomposition group** (`pointCoverCompletionHom_apply_eq`,
   `pointCoverCompletionHom_mem_stabilizer`). Read through `s ∘ τ`, `pointCoverCompletionHom`
   is `completionGaloisHom cx` of the element viewed over `F`. Elements of `Gal(F^sep/F)`
   preserve the valuation of `F^sep` (`sepValuation_completionGaloisHom`, from
   `Langlands.LocalGalois.SepClosed.closureValuation_algEquiv_apply`), so by the hypothesis on valuation rings the image of
   `pointCoverCompletionHom cx τ s` preserves `v_c`, that is, lies in the stabilizer of the place
   of `c` (`PlaceCompletionDatum.mem_stabilizer_iff`).
2. **The embedding of `K_c` into `E`** (`mem_pointCoverCompletionField_of_mem`,
   `coverDecompositionEmbedding`). An element `b` of the decomposition field `K_c`
   (`placeDecompositionField Y c.W c.Q`, the fixed field of that stabilizer) has `ι(s(τ b))`
   fixed by the absolute Galois group of `E`, hence in `E`
   (`InfiniteGalois.mem_range_algebraMap_iff_fixed`). This gives a ring homomorphism
   `K_c → E`, `b ↦ ι(s(τ b))`.
3. **Density** (`symm_mem_placeDecompositionField`, `denseRange_coverDecompositionEmbedding`).
   For any topology on `E` making it a topological division ring in which `F → E` is continuous,
   the closure `M` of the image of `K_c` is a closed subfield of `E`. The preimage under
   `s ∘ τ` of the decomposition field of `cx` lies in `K_c` (conjugation by `τ` and `s` carries
   the stabilizer of `c` into that of `cx`, by `PlaceCompletionDatum.valuation_apply_of_mem_stabilizer`
   and the hypothesis on valuation rings), so `M` contains the image of that decomposition
   field, which is dense in `F` (`cx.datum.denseRange`); as `F → E` is continuous, `M` contains
   `F`. It also contains the generators `ι(s(τ(K(Y))))` of `E` over `F`, so `M = E`.
4. **The same valuation relation** (`sepValuation_le_iff_of_le_one_iff`,
   `vle_iff_coverDecompositionEmbedding`). On `K_c`, the relation `≤ᵥ` of `E` pulled back along
   the embedding of step 2 is that of `a ↦ v_x(s(τ a))`: the valuation of `E` is, up to
   equivalence, the restriction of a valuation of `F^sep` extending it
   (`Langlands.LocalGalois.SepClosed.closureValuation_extends`), and the valuations of `F^sep` over `F` and over `E` are
   equivalent (`Langlands.Ramification.Local.closureValuation_isEquiv`). Valuations with the same
   valuation ring define the same order (`Valuation.isEquiv_of_val_le_one`), so this is the
   relation of `v_c`, which is the relation of `κ_c((t))` pulled back along `c.datum.ι₀`
   (`PlaceCompletionDatum.vle_iff_sepValuation`).
5. **The isomorphism of completions** (`exists_pointCoverCompletion_semilinear`). With the
   uniform structure of the topological additive group `E`, which is complete, steps 3 and 4 and
   `exists_ringEquiv_of_denseRange` give a continuous ring isomorphism `e : E ≃ κ_c((t))` with
   `e ∘ coverDecompositionEmbedding = c.datum.ι₀`; it preserves `≤ᵥ`
   (`vle_iff_of_continuous`). By `exists_ringEquiv_sepClosure_extending`, `e` extends to some
   `Θ₁ : F^sep ≃ κ_c((t))^sep`. The embeddings `Θ₁ ∘ ι ∘ s ∘ τ` and `c.datum.ι` of `K(Y)^sep`
   agree on `K_c`, and `c.datum.φ` identifies `Gal(κ_c((t))^sep/κ_c((t)))` with
   `Gal(K(Y)^sep/K_c)` compatibly with `c.datum.ι`, so `exists_galois_intertwining` gives
   `σ` with `σ ∘ c.datum.ι = Θ₁ ∘ ι ∘ s ∘ τ`. Then `Θ = σ⁻¹ ∘ Θ₁` lies over `e` and satisfies
   `Θ ∘ ι ∘ s ∘ τ = c.datum.ι`.
6. **The Galois homomorphisms** (`pointCoverCompletionHom_eq_comp_semilinearAutCongr`).
   `pointCoverCompletionHom cx τ s` equals conjugation by `Θ`
   (`Langlands.Ramification.Local.semilinearAutCongr e Θ`) followed by
   `completionGaloisHom c`, the datum isomorphism `c.datum.φ` followed by the inclusion of the
   decomposition group. Both sides are compared after applying the injective `c.datum.ι`, using
   `Θ ∘ ι ∘ s ∘ τ = c.datum.ι` and `completionGaloisHom_ι`.
7. **Transport of the upper groups**
   (`map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup`). Conjugation by `Θ` maps
   `G^v` of `E` onto `G^v` of `κ_c((t))`
   (`Langlands.Ramification.Local.map_localAbsoluteUpperRamificationGroup_of_semilinear`, which
   needs `e` to preserve `≤ᵥ` and `Θ` to lie over `e`); `Subgroup.map_map` concludes.
8. **The statement** (`coverCompletionUpperRamification`). The topology of
   `localTopologicalData F E` is the module topology over `F`, so `F → E`, `a ↦ a • 1`, is
   continuous. The theorem uses the comparison of step 7 at every positive index `v`.

## Declarations

- `sepValuation_completionGaloisHom`, `sepValuation_le_iff_of_le_one_iff`,
  `pointCoverCompletionHom_apply_eq`, `pointCoverCompletionHom_mem_stabilizer`,
  `mem_pointCoverCompletionField_of_mem`, `symm_mem_placeDecompositionField`: the valuation and
  stabilizer facts of steps 1–3.
- `coverDecompositionEmbedding` (with `coe_coverDecompositionEmbedding`),
  `denseRange_coverDecompositionEmbedding`, `vle_iff_coverDecompositionEmbedding`: the dense
  embedding of `K_c` into `E` and its valuation relation.
- `exists_pointCoverCompletion_semilinear`: the isomorphisms `e` and `Θ` of step 5, for any
  local-field structure on `E` extending the valuation of `F` in which `F → E` is continuous.
- `pointCoverCompletionHom_eq_comp_semilinearAutCongr`,
  `map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup`,
  `coverCompletionUpperRamification`: steps 6–8.

The proofs of `exists_pointCoverCompletion_semilinear`,
`map_pointCoverCompletionHom_localAbsoluteUpperRamificationGroup` and
`coverCompletionUpperRamification` raise `maxHeartbeats` to 1600000, and all declarations except
`sepValuation_le_iff_of_le_one_iff` raise `synthInstance.maxHeartbeats` to 400000, for the
elaboration of the completion fields and their instances.

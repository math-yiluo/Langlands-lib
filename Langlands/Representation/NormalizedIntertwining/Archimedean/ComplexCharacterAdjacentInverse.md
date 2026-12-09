# Inversion of adjacent normalized swaps on complex character blocks

## Result

`ComplexAdjacent.complexCharacterAdjacentInverse_singletons p hp a π hπ` says the following.
Let `π_1, …, π_n` be irreducible admissible blocks of `GL_1(ℂ)`, that is, arbitrary continuous
characters of `ℂˣ`, not necessarily unitary. Let `w` be the transposition of the adjacent
positions `p` and `p + 1` (`p + 2 ≤ n`). Then
`NormalizedCocycleAt complexParameterSystem a w w π` holds: for normalized presentations `P`
of `N(w, π, ·)`, `Q` of `N(w, wπ, ·)` and `R` of `N(w², π, ·) = N(1, π, ·)`, the cleared
composition identity holds at every `s`. Where the denominators do not vanish this is
`N(w, wπ, ws) N(w, π, s) = 1`, the case of MW 1989 §I.1 (1) with `σ = σ' = w`.

The Library theorem `discreteSeriesAdjacentInverse_complex` (module
`Archimedean/ComplexAdjacentInverse`) proves the same identity for discrete-series blocks of
the complex parameter system. This module removes that restriction for blocks of `GL_1(ℂ)`.

## Proof

The proof follows the Library proof of `discreteSeriesAdjacentInverse_complex` and uses its
private lemmas.

1. Each `π_i` is the character block of some `ComplexCharacterData`
   (`exists_complexCharacterData_of_block`). The pair `ρ = (π_p, π_{p+1})` of `GL_1(ℂ)` blocks
   carries normalized presentations `P₂`, `Q₂`, `R₂` for the swap of `Fin 2` and its square.
   They come from `exists_complexNormalizedPresentation` applied to the Library theorem
   `unnormalizedPresentationExistence`, and so need no discreteness. The Library theorem
   `complexRankOneInverse` gives the cleared inverse identity for `P₂`, `Q₂`, `R₂`.
2. The ambient and pair denominators define open dense sets of parameters (the pair
   parameter map `pairParameter p hp` is differentiable and surjective). Take a point `t₀` of
   their intersection and form the composite family `T = P.compPermuted Q`. By
   `weighted_num_eq_of_nonempty_open`, the cleared identity `R.den • T.num = T.den • R.num`
   holds everywhere once `T` and `R` have the same value on that open set.
3. At a point `t` of the open set, values are compared on the compact picture
   (`complex_singleton_eq_of_compact`). For `k` in the unitary group, the value of `P` at `t`
   on the slice through `k` is the value of `P₂` on the pair slice (`pairSlice`,
   `pairSlice_normalized_value`). The same holds for `Q` after reindexing
   (`pairSlice_normalized_value_reindex`). Then `Q₂ ∘ P₂ = R₂` on the pair, and `R₂` and `R`
   act as the identity (`normalizedValue_identity_apply`). Together these give
   `(Q(wt) P(t) f)(k) = f(k) = (R(t) f)(k)`.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, property (1), printed p. 607, for `σ = σ' = w`. J. Arthur, *Intertwining operators and
residues I. Weighted characters*, J. Funct. Anal. 84 (1989), Theorem 2.1, (R2), printed p. 28.
The Lean proof reduces to the rank-one identity on `GL_1(ℂ) × GL_1(ℂ)` of the Library module
`Archimedean/ComplexRankOneInverse` and does not follow these sources line by line.

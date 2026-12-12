# Proof of the reduction of the open-chamber opposite intertwiner

`temperedOppositeIntertwining_of_inputs R hA hB hC` derives
`TemperedOppositeIntertwiningStatement R` from `OppositeRadicalConjugationStatement R`,
`OppositeRadicalXiMajorantStatement R` and `TemperedOppositeNonvanishingStatement R`.

`temperedOppositeIntertwiningReduction R` proves
`TemperedOppositeIntertwiningReductionStatement R` by applying
`temperedOppositeIntertwining_of_inputs`; the hypothesis `InductionBasicStatement` of that
statement is not used, because the one consequence of it that the construction needs,
admissibility of the normalized induction from `P.opposite`, is proved in the Library
(`ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible`, used in
`TemperedOppositeVector`).

## Proof of `temperedOppositeIntertwining_of_inputs`

Let `(P, σ, ν)` be Langlands data (`IsLanglandsData`: `σ` irreducible tempered and
`ν` in the open positive chamber) and `μ` a Haar measure on `N̄` for its Borel σ-algebra.
`normalizedInductionSmoothComparison`, applied to `P` and to `P.opposite`, gives linear
maps `represent`, `represent'` from the Harish-Chandra spaces to smooth vectors that invert
the embeddings, commute with `K`, and differentiate the Lie algebra action.

- **The intertwiner.** `j = oppositeMap represent μ …` (module `TemperedOppositeLie`). It is
  an intertwiner of `(𝔤, K)`-modules by `oppositeMap_kAction` and `oppositeMap_lieAction`.
- **The formula.** For `x`, take `F = represent x` and `F' = represent' (j x)`; their classes
  are `x` and `j x`. For `z` `K ∩ M`-finite (`mem_leviFinite_iff`), integrability of
  `n̄ ↦ ⟪z, F(g n̄)⟫` is `integrable_inner_apply_mul` and the formula is
  `inner_represent_oppositeMap`.
- **Nonvanishing.** `TemperedOppositeNonvanishingStatement` gives a smooth `F` with `K`-finite
  class `x` and a `K ∩ M`-finite `z` with `∫ ⟪z, F(n̄)⟫ dn̄ ≠ 0`. The embedding of smooth
  vectors is injective (`normalizedInductionEmbed_injective`, module
  `LanglandsQuotientUniqueFromInputs`), so `represent x = F`. If `j = 0`, then
  `F'_{j x} = 0` and the formula at `g = 1` gives `0 = ∫ ⟪z, F(n̄)⟫ dn̄`, a contradiction.

## Origin

This is the construction of Wallach, *Real Reductive Groups I* (1988), §§5.3.1–5.3.4,
printed pp. 144–146, and Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups* (2nd ed., 2000), IV.4.2–4.4, printed pp. 83–84, carried
out with scalar integrals against `K ∩ M`-finite vectors. The supporting modules are
`TemperedOppositeIntegralBound`, `TemperedOppositeGeometry`,
`TemperedOppositeRepresenting`, `TemperedOppositeCompactValues`,
`TemperedOppositeKeyLemma`, `TemperedOppositeValues`, `TemperedOppositeVector` and
`TemperedOppositeLie`.

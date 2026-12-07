# Adjacent holomorphy for tempered blocks from the strict and the unitary cases

## Statements

Throughout, `F` is a field with `[RCLike F] [MeasurableSpace F]` and `S : ParameterSystem F` is archimedean parameter data for `F` (for example `realParameterSystem` or `complexParameterSystem`).

- **`TemperedUnitarizableFor F S`.** Every block `b` of `GL_n(F)` that is irreducible and admissible (`b.IsIrreducibleAdmissible`) and tempered for `S` (`IsTemperedBlock S b`) is unitarizable for `S` (`S.IsUnitarizable b`).
- **`temperedAdjacentHolomorphy_of_strict_of_unitary`.** Assume the following five hypotheses:
  1. `TemperedStrictUnnormalizedNonvanishing S` (module `TemperedStrictTransfer`). For tempered irreducible admissible blocks and `s` on the strict inversion cone of `σ`, some unnormalized presentation of `M(σ, π, ·)` is regular at `s`, with nonzero value there.
  2. `AdjacentUnitaryHolomorphyFor F S` (module `AdjacentUnitaryHolomorphy`). This is MW §I.1 (3) for adjacent swaps of irreducible admissible unitarizable blocks on the line `Re(s_i - s_j) = 0`.
  3. `TemperedUnitarizableFor F S`.
  4. For every `a`, `xs`, `ys`, the function `z ↦ S.pairEpsilon xs ys a z` is complex differentiable on `ℂ`.
  5. For every permutation `σ`, every family `ds` of parameter lists whose entries all have real exponent `0`, and every `s` with `0 ≤ Re(s_i - s_j)` on `permutationInversions m σ`, `normalizingNumerator S σ ds s ≠ 0`.

  Then `TemperedAdjacentHolomorphy S` (module `TemperedAdjacentReduction`). For irreducible admissible tempered blocks `π`, adjacent indices `i`, `j` with `i + 1 = j`, and `s` with `0 ≤ Re(s_i - s_j)`, `N((i j), π, ·)` for `ψ_a` is holomorphic at `s`.
- **`temperedHolomorphyStatement_of_unitary_inputs`.** `TemperedHolomorphyStatement` (MW §I.1 (2) for `GL_N(ℝ)` and `GL_N(ℂ)`, module `TemperedHolomorphy`) follows from the following hypotheses: `NormalizedCocycleFor` for `ℝ` and for `ℂ`, `AdjacentUnitaryHolomorphyStatement`, `TemperedUnitarizableFor` for `ℝ` and for `ℂ`, and `TemperedStrictUnnormalizedNonvanishing` for `realParameterSystem` and `complexParameterSystem`.

## Proof

**Adjacent holomorphy.** Let `i + 1 = j` and `0 ≤ Re(s_i - s_j)`. The proof splits into two cases.

- *Strict case, `0 < Re(s_i - s_j)`.* The only inversion of the adjacent transposition `(i j)` is `(i, j)` (`permutationInversions_adjacentSwap`, module `InversionRoots`). Hence `s` lies on the strict inversion cone of `(i j)`, and hypothesis 1 gives an unnormalized presentation `U` regular at `s`. The blocks have tempered parameters `ds` (`exists_temperedBlockParameters`, module `TemperedParameters`). Hypothesis 5 makes the normalizing numerator nonzero at `s`. `normalizedHolomorphicAt_of_unnormalized` (module `NormalizePresentation`) then gives holomorphy of `N((i j), π, ·)` at `s`, using hypothesis 4.
- *Unitary case, `Re(s_i - s_j) = 0`.* By hypothesis 3, every block is unitarizable, and hypothesis 2 applies directly.

**The statement for `ℝ` and `ℂ`.** `temperedHolomorphyStatement_of_inputs` (module `TemperedHolomorphyReduction`) derives `TemperedHolomorphyStatement` from the cocycle, `TemperedAdjacentHolomorphy` and `TemperedStrictUnnormalizedNonvanishing`, for each of `ℝ` and `ℂ`. The adjacent input comes from the first theorem. For `ℝ`, hypotheses 4 and 5 are `realPairEpsilon_differentiable` and the first part of `realNormalizingFactors_ne_zero_of_tempered` (module `NormalizePresentation`). For `ℂ` they are `complexPairEpsilon_differentiable` and the first part of `complexNormalizingFactors_ne_zero_of_tempered`.

## Source

Mœglin and Waldspurger state §I.1 (2) and (3) on p. 607. In the proof on p. 608 they decompose `N(σ, π, ·)` into operators for elementary symmetries, each covered either by (3) or by the strict case of (2) ([B-W], p. 332). This file records that step for one adjacent transposition, with the unitarizability of tempered representations as an explicit hypothesis. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–608](https://www.numdam.org/articles/10.24033/asens.1595/)

# Archimedean normalized operators at unitary parameters are isomorphisms: proof

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismProof`.

## Main statement

The theorem `Langlands.NormalizedIntertwining.Archimedean.unitaryIsomorphism` proves
`UnitaryIsomorphismStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphism`): for
`F = ℝ` and `F = ℂ`, every `a ∈ Fˣ`, every block shape `B` of `N`, every family
`π_1, …, π_m` of irreducible admissible unitarizable blocks, every `σ ∈ S_m` and every
`s ∈ ℂ^m` with `Re(s_i - s_j) = 0` for all inversions `(i, j)` of `σ`, the normalized operator
`N(σ, π, ·)` for the additive character `ψ_a` is holomorphic at `s`, and every value of it at
`s` is a bijective map from the `K`-finite induced space of `(π, s)` to that of `(σπ, σs)`.
This is Mœglin–Waldspurger (1989), §I.1, property (3), for `GL_N(ℝ)` and `GL_N(ℂ)`.

## Proof

The theorem applies one reduction to two proved inputs.

- `unitaryIsomorphismReduction` (module `Archimedean.UnitaryIsomorphismReductionProof`) proves
  `UnitaryIsomorphismReductionStatement`: the cocycle relation `NormalizedCocycleStatement`
  (MW §I.1 (1)) and the holomorphy statement `UnitaryInversionHolomorphyStatement` (the first
  assertion of MW §I.1 (3)) together imply `UnitaryIsomorphismStatement`. Its Markdown page
  describes the argument: for values `A`, `C` of `N(σ, π, s)` and `B` of `N(σ⁻¹, σπ, σs)`,
  the cocycle relation for `(σ⁻¹, σ)` and `(σ, σ⁻¹)` shows that `B ∘ A` and `C ∘ B` are the
  identity map, and hence `A` is bijective.
- `normalizedCocycle` (module `Archimedean.NormalizedCocycleProof`) proves
  `NormalizedCocycleStatement`.
- `unitaryInversionHolomorphy` (module `Archimedean.UnitaryInversionHolomorphyProof`) proves
  `UnitaryInversionHolomorphyStatement`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, properties (1) and (3), printed pp. 607–608.

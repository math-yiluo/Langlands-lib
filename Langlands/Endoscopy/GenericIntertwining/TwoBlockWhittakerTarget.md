# Multiplicity one for the exchanged two-block Jacquet functional

This module completes, for the exchanged shape, the comparison of `TwoBlockWhittakerComparison`.
Notation: `B₀ = Shahidi.twoBlocks (m+1) (n+1)`, blocks `π = twoBlockFactors π₀ π₁`, `τ` the
transposition, `E = permutedShape B₀ τ` the shape `(n+1, m+1)` with blocks `τ π`.

## Results

- `functional_equiv_eigen`: for an equivalence `e` of representations `ρ ≅ σ` of a monoid, a
  functional `ℓ` with `ℓ(σ(g) e(v)) = c · ℓ(e(v))` also satisfies `ℓ(e(ρ(g) v)) = c · ℓ(e(v))`.
- `source_swapRank_upperUnipotent`: let `Ω'` be a Whittaker functional, for the entrywise
  character of `ψ`, of the `BlockModels` induction of `E` at `τ s`. Let `u` be an upper
  unipotent element of `GL_(n+1+m+1)`. Then acting on an induced vector `v` by the rank swap
  `Shahidi.swapRank (m+1) (n+1) u` multiplies `Ω'(source v)` by the standard character
  `standardCharacter ψ (n+1+m) u`. The rank swap of `u` is upper unipotent, and
  `entrywiseCharacter_swapRank` compares the two characters.
- `target_eq_mul_leviTargetFunctional`: let Shahidi's source induction of the exchanged pair
  `(π₁, π₀)` at `-(s 0 - s 1)` be of Whittaker type, and let the exchanged Jacquet functional
  `J' (-(s 0 - s 1))` be nonzero. Then every such `Ω'` satisfies
  `Ω'(source f) = κ' · leviTargetFunctional J' s f` for some `κ'` and every vector `f` of the
  induced model of `E` at `τ s`.

## Proof of the comparison

`target_eq_mul_leviTargetFunctional` applies `exists_eq_mul_of_isOfWhittakerType` to the linear
equivalence `balancedTargetChart`. The upper unipotent group of `GL_(n+1+m+1)` acts on the
induced model of `E` through the rank swap. `balancedTargetChart_upperUnipotent` and
`source_swapRank_upperUnipotent` give the equivariance of the chart and the Whittaker property
of `f ↦ Ω'(source f)` for this action. The functional `leviTargetFunctional` is the exchanged
Jacquet functional read through the chart (`leviTargetFunctional_eq_chart`).

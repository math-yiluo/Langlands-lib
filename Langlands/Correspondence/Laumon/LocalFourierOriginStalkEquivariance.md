# The comparison of stalks at the origin is equivariant

Module `Langlands.Correspondence.Laumon.LocalFourierOriginStalkEquivariance`. It imports
`LocalFourierOriginStalkMap` and `OriginPhaseEquivariance`.

## Results

Let `S` be vanishing-cycle maps for the global chart at `(0, ∞')`, `T` a local Fourier system,
`K` a bounded constructible complex on the affine line and `V` a lisse sheaf on the punctured trait
at the origin. Let `σ` be an element of `Gal(endGenericClosure k/endField k)`.

- `localFourierOriginStalkMapOf_comm`. Let `Θ` be a morphism as in `localFourierOriginStalkMapOf`
  that intertwines the arithmetic actions on the strict local special fibre, in the sense of
  `IsLocalFourierChartEquivariant ℓ ψ .zeroInfinity S T K _ Θ`. Then

  ```
  H⁻¹(localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ) ≫ localFourierOriginStalkMapOf ℓ ψ K V Θ
    = localFourierOriginStalkMapOf ℓ ψ K V Θ ≫ localFourierZeroInfinityAction ℓ ψ T V σ.
  ```

  So the map of stalks intertwines the arithmetic action on degree `-1` of the global stalk at
  `(0, ∞')` with the action that defines `F^(0,∞')(V)`.
- `localFourierOriginStalkMap_comm` is the same statement for
  `localFourierOriginStalkMap ℓ ψ T bc K V q t θ`, that is, for `Θ` the chart comparison
  `localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ`.

## Proof

The hypothesis provides, for `σ`, a compatible element `sq` together with the square `hsq` that
expresses the equivariance of `Θ`. The naturality of the stalk actions along maps of stalk
complexes (`pointStalkAction_comp_pointComplexMap_pullback`) turns `hsq` into a commutative square
of stalk complexes at the strict point. The compatibility of the stalk action with the shift by
`[2]` (`pointStalkAction_shiftedChartAction`) and the abstract lemma
`homology_shift_intertwining_aux` then move this square through the stalk shift and the degree shift
`H⁻¹(C[2]) ≅ H¹(C)`. The resulting square is the statement after unfolding
`localFourierOriginStalkMapOf`. The final identification is checked by the kernel through
`opaque_cast` (module `Langlands.Tactic.OpaqueExpand`). `localFourierOriginStalkMap_comm` is the
first result applied to the chart comparison.

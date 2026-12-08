# Naturality of the comparison of stalks at the origin

Module `Langlands.Correspondence.Laumon.LocalFourierOriginChartNaturality`. It imports
`LocalFourierOriginStalkNaturality`.

## Result

`localFourierOriginStalkMap_naturality`. Fix a local Fourier system `T` and a kernel
identification `bc` for the phase `(0, ∞')`. Let `M` be a map of global vanishing cycles
`localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₁ ⟶ … K₂`, and let
`v : localFourierInput ℓ V₁ ⟶ localFourierInput ℓ V₂` be a map of inputs. Let
`qᵢ : K_i|_{T₀}[-1] ⟶ j₀! (localFourierInput ℓ Vᵢ)` be morphisms, `tᵢ` chart exchanges for `Kᵢ` and
`θᵢ` shift comparisons of the vanishing cycles of the strict local kernels of `Vᵢ`. Assume that,
after pullback to the closed point `localFourierStrictPoint k`,

```
sp^*(M) ≫ localFourierChartComparison ℓ ψ .zeroInfinity T bc K₂ q₂ t₂ θ₂
  = localFourierChartComparison ℓ ψ .zeroInfinity T bc K₁ q₁ t₁ θ₁ ≫ (T(pl^*(LFK(v))))[2]
```

(hypothesis `hchart`). Here `LFK = localFourierKernel ℓ ψ .zeroInfinity`, `pl` is the strict chart
projection of the local chart, and `T(-)` is the map of vanishing cycles given by the system `T`.
Then

```
H⁻¹(stalk of M at (0, ∞')) ≫ localFourierOriginStalkMap ℓ ψ T bc K₂ V₂ q₂ t₂ θ₂
  = localFourierOriginStalkMap ℓ ψ T bc K₁ V₁ q₁ t₁ θ₁ ≫ localFourierStalkMap ℓ ψ .zeroInfinity T v.
```

So the comparison of stalks is natural in `(K, V, q)` whenever the chart comparisons are natural
at the closed point.

## Proof

This is `localFourierOriginStalkMapOf_naturality` (module `LocalFourierOriginStalkNaturality`)
applied to the two chart comparisons and to `N = T(pl^*(LFK(v)))`. Its hypothesis is `hchart`. The
conclusion is the statement after unfolding `localFourierOriginStalkMap` and
`localFourierStalkMap`. Both identifications go through `opaque_cast`
(module `Langlands.Tactic.OpaqueExpand`), and the kernel checks the unfoldings of the local Fourier
abbreviations.

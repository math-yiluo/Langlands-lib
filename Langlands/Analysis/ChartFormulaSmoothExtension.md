# Smooth extension along chart-smooth coordinates

Lean module: `Langlands.Analysis.ChartFormulaSmoothExtension`, namespace
`Langlands.Analysis`.

## Statement

`exists_contDiff_extension_of_chartFormula` works with the following data.

- `M` is a `C^∞` manifold modelled on a real normed space `E`, with the model `𝓘(ℝ, E)`.
- `ι : M → V` is an inducing map into a finite-dimensional real normed space `V`.
- For every `y ∈ M` there are an open set `W ⊆ V` and a map `Ψ : V → E` that is `C^∞` on `W`.
  Every `w` in the source of the preferred chart `chartAt E y` satisfies `ι w ∈ W` and
  `chartAt E y w = Ψ (ι w)`.

Under these hypotheses, every `C^∞` function `f : M → ℂ` with compact support is of the form
`f = Φ ∘ ι` for a `C^∞` function `Φ : V → ℂ`.

In applications `ι` is a finite system of regular-function coordinates on a real algebraic
group. The charts are quotients of regular functions, so they are smooth functions of these
coordinates wherever the denominators do not vanish.

## Proof

*Local extensions.* Fix `y` and write `φ` for the chart at `y`. Since `ι` is inducing, the open
source of `φ` is `ι⁻¹ O` for an open `O ⊆ V`. The function `f ∘ φ.symm` is `C^∞` on the chart
target, because `f` is smooth and the inverse chart is smooth on its target
(`contMDiffOn_chart_symm`). Put

`U_y = O ∩ (W ∩ Ψ⁻¹(φ.target))`, and `F_y = f ∘ φ.symm ∘ Ψ`.

The set `U_y` is open since `Ψ` is continuous on the open set `W`. The function `F_y` is `C^∞`
on `U_y`, and `ι y ∈ U_y`. If `ι w ∈ U_y`, then `w` lies in the chart source, so
`Ψ (ι w) = φ w` and `F_y (ι w) = f w`.

*Gluing.* The set `ι(tsupport f)` is compact, hence closed in `V`, and the open sets `U_y`
cover it. By `SmoothPartitionOfUnity.exists_isSubordinate` there is a smooth partition of unity
`(ρ_y)` on `V`. It is indexed by the points of `M`, sums to `1` on `ι(tsupport f)`, and has
`tsupport ρ_y ⊆ U_y`. Put `Φ = ∑ᶠ y, ρ_y • F_y`. It is smooth by
`SmoothPartitionOfUnity.contMDiff_finsum_smul`, because each `F_y` is smooth near every point
of `tsupport ρ_y`.

At `ι w`, every term with `ρ_y (ι w) ≠ 0` has `ι w ∈ U_y`, so `F_y (ι w) = f w`. Hence
`Φ (ι w) = (∑ᶠ y, ρ_y (ι w)) • f w`. This equals `f w` when `w ∈ tsupport f`, because the sum
is then `1`. Otherwise `f w = 0`, and both sides vanish.

## Provenance

This is the standard construction of extensions from embedded submanifolds by local
extension and a partition of unity, specialised to charts given by ambient formulas. There is
no separate literature source.

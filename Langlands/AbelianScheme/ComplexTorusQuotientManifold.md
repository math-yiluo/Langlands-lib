# The complex torus `ℂ^d / Λ` as a compact analytic manifold

Module `Langlands.AbelianScheme.ComplexTorusQuotientManifold`, namespace
`Langlands.AbelianScheme.ComplexTorusQuotient`.

Let `Λ` be a `ℤ`-submodule of `Fin d → ℂ`. The module makes the quotient group
`ℂ^d / Λ` into a complex analytic manifold modelled on `Fin d → ℂ` when `Λ` is
discrete. The quotient map is then an analytic local diffeomorphism, and the
quotient is compact when `Λ` is a full lattice. This is the complex manifold
structure on `ℂ^d / Λ` that J. S. Milne, *Introduction to Shimura Varieties*
(in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay
Mathematics Proceedings 4, 2005), §6, printed p. 317 (PDF p. 329; literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`), describes in one
sentence: "For a lattice Λ in Cⁿ, make Cⁿ/Λ into a complex manifold by
endowing it with the quotient structure." The module proves that this quotient
structure exists and has the expected properties.

## Definitions

- `Torus Λ`: the quotient group `(Fin d → ℂ) ⧸ Λ.toAddSubgroup`, with its
  additive group structure and the quotient topology.
- `proj Λ : (Fin d → ℂ) → Torus Λ`: the quotient map `QuotientAddGroup.mk`.
- `lift Λ f hf : Torus Λ → α`: the map induced by `f : (Fin d → ℂ) → α` with
  `hf : ∀ x y, x - y ∈ Λ → f x = f y`. `lift_proj` gives
  `lift Λ f hf (proj Λ x) = f x` (by `rfl`).

## Results without topology on `Λ`

- `proj_surjective`, `continuous_proj`.
- `proj_eq_iff x y : proj Λ x = proj Λ y ↔ x - y ∈ Λ`. Mathlib's
  `QuotientAddGroup.eq` gives `-x + y ∈ Λ`, which is the negative of `x - y`.

## Results for discrete `Λ` (`[DiscreteTopology Λ]`)

- `isLocalHomeomorph_proj`: `proj Λ` is a local homeomorphism. Mathlib's
  `AddSubgroup.isAddQuotientCoveringMap_of_comm` shows that the quotient of
  `ℂ^d` by a discrete subgroup is a covering map.
- The charted space instance on `Torus Λ` is Mathlib's
  `IsLocalHomeomorph.chartedSpace`. The chart at `q` is a local inverse of
  `proj Λ` (`IsLocalHomeomorph.localInverseAt`). `proj_chartAt` gives
  `proj Λ (chartAt q q') = q'` on the chart's source, and `chartAt_symm_eq`
  shows that the inverse of every chart is `proj Λ`.
- `eventuallyEq_add_of_sub_mem`: let `f` be continuous on an open set `U` with
  `f y - y ∈ Λ` for all `y ∈ U`. Near each `y₀ ∈ U`, `f` equals the translation
  `y ↦ y + (f y₀ - y₀)`. The map `y ↦ f y - y` is continuous with values in the
  discrete set `Λ`, so it is locally constant. `contDiffAt_of_sub_mem`
  concludes that `f` is analytic (`ContDiffAt ℂ ω`) at `y₀`.
- `contDiffAt_comp_proj`: if `L` is an open partial homeomorphism from the torus
  to `ℂ^d` with `proj Λ (L q) = q` on its source, then `L ∘ proj Λ` is analytic
  at every `y` with `proj Λ y` in the source. Here `L (proj Λ y') - y' ∈ Λ`
  by `proj_eq_iff`, and `contDiffAt_of_sub_mem` applies.
- `isManifold_torus`: `Torus Λ` is an analytic manifold
  (`IsManifold 𝓘(ℂ, Fin d → ℂ) ω`). A transition map
  `(chartAt q') ∘ (chartAt q).symm` is `chartAt q' ∘ proj Λ`. It moves each point
  of its open source by a vector of `Λ`, so `contDiffAt_of_sub_mem` applies.
- `contMDiff_proj`: `proj Λ` is analytic. In charts it is `chartAt ∘ proj Λ`,
  and `contDiffAt_comp_proj` applies.
- `contMDiffOn_localInverse y`: the local inverse of `proj Λ` at `y` is analytic
  on its source. In charts it is again of the form `L ∘ proj Λ`.
- `isLocalDiffeomorph_proj`: `proj Λ` is an analytic local diffeomorphism
  (`IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω`). At `y` the partial
  diffeomorphism is the inverse of the local inverse of `proj Λ` at `y`. Its
  forward map is `proj Λ` (`contMDiff_proj`), and its inverse is the local
  inverse (`contMDiffOn_localInverse`).
- For `[IsZLattice ℝ Λ]`, `Torus Λ` is compact (`CompactSpace`). It is the
  image of a continuous `Λ`-periodic map, and Mathlib's
  `IsZLattice.isCompact_range_of_periodic` says that such an image is compact.

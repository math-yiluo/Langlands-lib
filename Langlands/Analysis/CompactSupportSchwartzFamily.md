# Uniform Schwartz bounds for sections of a compactly supported smooth function

Module `Langlands.Analysis.CompactSupportSchwartzFamily`. Let `X`, `V`, `W` be real normed
spaces and `f : X × V → W` smooth (`ContDiff ℝ ∞`) with compact support.

## Results

- `iteratedFDeriv_section`: the `n`-th derivative of the section `Λ ↦ f(x, Λ)` at `Λ` is the
  `n`-th derivative of `f` at `(x, Λ)` composed with the inclusion `inr : V → X × V` in every
  argument. Proof: write the section as `p ↦ f(p + (x, 0))` composed with `inr`, and use
  Mathlib's `ContinuousLinearMap.iteratedFDeriv_comp_right` and
  `iteratedFDeriv_comp_add_right`.
- `norm_iteratedFDeriv_section_le`: hence `‖D^n_Λ f(x, Λ)‖ ≤ ‖D^n f(x, Λ)‖`, since
  `‖inr‖ ≤ 1`.
- `exists_bound_section_iteratedFDeriv`: for all `k`, `n` there is `B` with
  `‖Λ‖^k ‖D^n_Λ f(x, Λ)‖ ≤ B` for every `x` and `Λ`. The function
  `(x, Λ) ↦ ‖Λ‖^k ‖D^n f(x, Λ)‖` is continuous with compact support, hence bounded; this is the
  argument of Mathlib's `HasCompactSupport.toSchwartzMap`, applied on `X × V`.
- `contDiff_section`, `hasCompactSupport_section` (for proper `V`), and `sectionSchwartz`: the
  section as a Schwartz function on `V`, with `sectionSchwartz_apply`.
- `exists_seminorm_sectionSchwartz_le`: for a finite set `s` of orders `(k, n)` the supremum
  over `s` of the Schwartz seminorms of `sectionSchwartz hf hc x` is bounded uniformly in `x`
  (`Seminorm.finset_sup_apply_le`, `SchwartzMap.seminorm_le_bound`).

## Use

These bounds give the uniformity in the parameters `λ` and `μ` that Lapid 2011, §8, p.328,
requires when he applies Lemma 8 (`Langlands.GMFamily.OrthogonalSetLimitStatement`) to the
families `d_Q(λ; ·)`: the constant of Lemma 8 multiplies a fixed finite supremum of seminorms.

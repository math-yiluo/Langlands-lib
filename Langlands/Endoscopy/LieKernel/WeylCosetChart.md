# The coset chart of the quotient by a centralizer

Module `Langlands.Endoscopy.LieKernel.WeylCosetChart`.

This module builds, for a `p`-adic group `G` with an exponential chart on its Lie algebra
`Y = 𝔱 ⊕ 𝔮` and a closed subgroup `H` whose Lie algebra is `𝔱` (in the application `H` is the
centralizer torus of a regular semisimple element and `𝔮` the image of its adjoint map), charts of
the coset space `H \ G` near the base coset: the map `w ↦ H e(w)` on small balls of `𝔮`. It
also computes what this chart does to measures. This is the local step behind the quotient
integration formula `∫_G = ∫_{H\G} ∫_H` (the relation `IsCompatible H dg dh ν` between Haar
measures and the quotient measure) in exponential coordinates. It supplies the quotient side,
with tangent space `𝔤/𝔱 ≅ 𝔮` at the base coset, of the Jacobian computation for the orbit map
`(T\G) × 𝔱 → 𝔤` in R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie
algebras*, in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4
(2005), §§7.2–7.3, p. 422.

## Contents

1. `map_restrict_eq_restrict_image`: let `C` be open, `f` continuous on `C` and `μ C < ∞`. If
   `ν (f '' W) = μ W` for every open `W ⊆ C`, then `(μ.restrict C).map f = ν.restrict (f '' C)`.
   Proof: both sides are finite Borel measures on `Γ`. For open `O`, `O ∩ f '' C =
   f '' (C ∩ f⁻¹' O)`, and `C ∩ f⁻¹' O` is an open subset of `C` because `f` is continuous on
   the open set `C`; so the hypothesis gives `ν (O ∩ f '' C) = μ (C ∩ f⁻¹' O)`, that is, the two
   sides agree on every open set (and on `univ`, taking `W = C`). Open sets form a π-system
   generating the Borel σ-algebra, so the two finite measures are equal
   (`MeasureTheory.ext_of_generate_finite`).
2. Section `Sum` (a complementary pair `𝔱`, `𝔮` of subspaces of a normed space `Y`):
   - `sumEquiv 𝔱 𝔮 hc : (𝔱 × 𝔮) ≃L[F] Y`, `(v, w) ↦ v + w` (`sumEquiv_apply`), with
     `sumEquiv_symm_coe_fst`, `sumEquiv_symm_coe_snd`;
   - `proj`, the projection onto `𝔱` along `𝔮`, with `proj_apply`, `proj_proj`,
     `mem_of_proj_eq`, `mem_of_proj_eq_zero`;
   - `lattice`, the additive subgroup of `y` whose two components have norm at most `1`
     (`coe_lattice`: it is the image of the closed unit ball of `𝔱 × 𝔮`), stable under `proj`
     (`proj_mem_lattice`). Its scaled copies are described by `mem_scaled_iff`, `coe_scaled`,
     `norm_le_of_mem_scaled`, `coe_mem_scaled_fst` and `coe_mem_scaled_snd`.
   - The maximum distance on `𝔱 × 𝔮` is ultrametric by the instance
     `Langlands.Analysis.WeylChart.prod_isUltrametricDist` from
     `Langlands.Analysis.Local.WeylChartCoordinates`.
3. Section `Image`: `imageSubgroup e B h₀ hcoset`. If a chart `e` with `e 0 = 1` carries the
   additive cosets `x + B` of an additive subgroup `B` to the left cosets `e x · e(B)`, then
   `e(B)` is a subgroup. `imageOpenSubgroup` is the same subgroup as an open subgroup, for `B`
   open inside the chart's source, and `coe_imageOpenSubgroup` gives its underlying set.
4. `cosetChart` (the main theorem). Hypotheses:
   - `e` is an exponential chart of `G` on `Y` read through `i` and `ρ` as in
     `Langlands.Endoscopy.LieKernel.WeylExpChart`;
   - `dg`, `dh` are Haar measures of `G` and `H`, `ν` is a quotient measure on `H \ G` compatible
     with them (`IsCompatible H dg dh ν`);
   - `dX = (dZ ⊗ dQ).map (sumEquiv 𝔱 𝔮 hc)` for Haar measures `dZ` on `𝔱` and `dQ` on `𝔮`;
   - (`ha`) on every open `W` in a neighbourhood `U ⊆ e.source` of `0`,
     `dg (e '' W) = a · dX W`;
   - (`hH₀`) near `0` in `𝔱` the chart is given by a map `f : 𝔱 → H`, continuous there, with
     `dh (f '' W) = b · dZ W` on open `W`, and `b > 0`;
   - (`hQ`) `e` separates small elements of `𝔮` modulo `H`: if `‖w‖, ‖w'‖ < ε` and
     `e w' · (e w)⁻¹ ∈ H` then `w = w'`.

   Conclusion: there is `R > 0` such that for every `t ≠ 0` in `F` with `‖t‖ ≤ R`, writing `Q`
   for the closed ball of radius `‖t‖` about `0` in `𝔮`, the map `w ↦ H e(w)` restricted to `Q`
   is an open embedding into `H \ G`, and it carries `(a / b) · dQ` restricted to `Q` to `ν`
   restricted to the image of `Q`.

## Proof of `cosetChart`

Put `Φ (v, w) = e⁻¹ (e v · e w)` on `𝔱 × 𝔮`. By `WeylExpChart.hasStrictFDerivAt_law`, `Φ` has
the invertible strict derivative `sumEquiv` at `0`, and near `0`, `e (Φ p) = e p.1 · e p.2`.
`Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt` (in
`Langlands/Analysis/NonarchimedeanChangeOfVariables.lean`) gives a radius `R₁` such that on every
closed ball `closedBall 0 r` with `0 < r ≤ R₁`, `Φ` is a bijection onto `sumEquiv '' closedBall 0 r`
and pushes `dZ ⊗ dQ` to `dX` restricted to the image.

`Langlands.Endoscopy.Tempered.exponentialFactor`, applied to the compact open `lattice` and the
projection `proj`, provides a neighbourhood `V` of `0`. On the scaled lattices
`B = t · lattice ⊆ V`, the chart carries additive cosets to left cosets. So `K = e(B)` is a
compact open subgroup (`imageOpenSubgroup`), and `B = sumEquiv '' closedBall 0 ‖t‖`. The radius
`R` is the least of `R₁` and the radii coming from `V`, `U`, the neighbourhood in (`hH₀`), the
neighbourhood where `e ∘ Φ` is the product, and `ε` (each halved).

Fix `t` and put `r = ‖t‖`, `Bt = closedBall 0 r ⊆ 𝔱`, `Q = closedBall 0 r ⊆ 𝔮`. Both are open
(the spaces are ultrametric) and compact.

- `A = H ∩ K` is `f '' Bt`. If `h ∈ H ∩ e(B)`, write `h = e (Φ p) = e p.1 · e p.2` with
  `p ∈ Bt × Q`. Then `e p.2 = f(p.1)⁻¹ h ∈ H`, and (`hQ`) with `w = 0` gives `p.2 = 0`. In
  particular `A` is compact.
- The map `m : A × Q → K`, `(h, w) ↦ h · e w`, is a homeomorphism. It is injective by (`hQ`),
  surjective because every element of `K` is `e (Φ p) = f(p.1) · e p.2`, and continuous from a
  compact space to a Hausdorff one.
- Measures. Using (1) with (`hH₀`) and (`ha`), `f` pushes `b · dZ` on `Bt` to `dh` on `A`, and
  `e` pushes `a · dX` on `B` to `dg` on `K`. The product of `b · dZ` on `Bt` and `(a/b) · dQ` on
  `Q` is `a · (dZ ⊗ dQ)` on `closedBall 0 r`. On that ball `f(v) · e(w) = e (Φ (v, w))`, and `Φ`
  pushes `dZ ⊗ dQ` to `dX` on `B`. So `m` pushes the product of `dh` (restricted to `A`) and
  `(a/b) · dQ` (restricted to `Q`) to `dg` restricted to `K`. Measurable extensions of `e` and
  `f` by constants off `B` and `Bt` make the push-forwards formal.

`Langlands.QuotientIntegration.compactOpenQuotientChart` (in
`Langlands/Analysis/Local/CompactOpenQuotientChart.lean`) turns this product decomposition of
`dg` on the compact open subgroup `K` into the statement on `H \ G`: `w ↦ H e(w)` is an open
embedding of `Q` and carries `(a/b) · dQ` on `Q` to `ν` on its range.

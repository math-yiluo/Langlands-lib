# Local and global Weyl integration for a commutative closed subgroup

The module `Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward` proves the Weyl
integration formula for the conjugation map `(H x, u) ↦ x⁻¹ u x` from `H \ G × H` to `G`, where
`H` is a closed commutative subgroup of a linear Lie group `G`. It proves a local form near every
regular point and a global form on the regular set. The Jacobian is the Weyl denominator
`D(u) = det (1 - Ad(u⁻¹))` on `𝔤 / 𝔥`.

Throughout, `G ⊆ 𝔸ˣ` with `h : IsExpLieAlgebra G 𝔤` (`𝔸` a finite-dimensional real Banach
algebra), `b` is a basis of `𝔤` indexed by `Fin d`, `W ≤ 𝔤` is a subspace, and `p : 𝔤 → 𝔤` is a
projection onto `W`: `p (p z) = p z`, `p z ∈ W`, and `p z = z` for `z ∈ W`. The charts
`translationChart b p v = e^Y e^{-X}` and `conjugationChart b p u₀ v = e^X u₀ e^Y e^{-X}`, with
`X = sliceX b p v = Z - p Z` and `Y = sliceY b p v = p Z` for `Z = b.equivFun.symm v`, come from
`Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian`.

## Definitions

- `IsExpLieAlgebra.IsAbelianLieSubgroup H W`: `H` is a commutative subgroup of `G` whose Lie
  algebra, in the exponential sense, is `W`. That is, `exp W ⊆ H`; for every `ε > 0` the
  elements of `H` in some neighbourhood of `1` are exponentials of vectors of `W` of norm `< ε`;
  `H` is commutative; the elements of `W` commute pairwise in `𝔸`; and `Ad(a)` fixes `W`
  pointwise for `a ∈ H`.
- `conjOrbitMap H hc : LeftQuotient H × H → G`, `(H x, u) ↦ x⁻¹ u x`, for a commutative `H`.
  It is well defined because `a⁻¹ u a = u` for `a, u ∈ H`, and it is continuous
  (`continuous_conjOrbitMap`).
- `sliceBox b p r R = {v | ‖X‖ < r ∧ ‖Y‖ < R}`, an open set (`isOpen_sliceBox`).
- `orbitChart b hpW hH g₀ u₀ v = (H e^{-X} g₀, u₀ e^Y) ∈ H \ G × H`. Through it the conjugation map
  becomes `g₀⁻¹ · conjugationChart b p u₀ v · g₀` (`conjOrbitMap_orbitChart`).
- `HasUniqueDecomposition b p H V`: for `v₁, v₂ ∈ V` and `a ∈ H`, if `e^{Y₁} e^{-X₁} = a e^{-X₂}`
  then `X₁ = X₂` and `a = e^{Y₁}`.
- `transverseDet W T`: the determinant of the map induced by `T` on `𝔤 / W` when `T` preserves
  `W`, and `0` otherwise. `weylDenominator W u = transverseDet W (1 - Ad(u⁻¹))`. For `u ∈ H`,
  `1 - Ad(u⁻¹)` preserves `W` (`le_comap_of_mem`), and `weylDenominator_eq_of_mem` gives the
  determinant on `𝔤 / W` directly.

## Coordinates and decomposition

- `eq_of_translationChart_eq_mul` and `exists_sliceBox_hasUniqueDecomposition`: if `U` is a
  neighbourhood of `0` on which the translation chart is injective, there are `0 < r ≤ r₀` with
  `sliceBox b p r₀ r₀ ⊆ U` and unique decomposition on `sliceBox b p r r₀`. Proof: take `r₀` so
  small that the `H`-elements near `1` are exponentials of `W`-vectors of norm `< r₀`, and `r` so
  small that `e^{-X₁} e^{X₂}` stays in that neighbourhood. If `e^{Y₁} e^{-X₁} = a e^{-X₂}`, then
  `e^{-X₁} e^{X₂} = e^{-Y₁} a` lies in `H`, so it is `e^{Y'}` with `Y' ∈ W`, `‖Y'‖ < r₀`. Now
  `e^{-X₁} = e^{Y'} e^{-X₂}` equates the translation chart at the points with coordinates
  `(X₁, 0)` and `(X₂, Y')`. Injectivity gives `X₁ = X₂` and `Y' = 0`, hence `a = e^{Y₁}`.
- `orbitChart_image`: on a box with unique decomposition, the image of the box under the orbit
  chart is the product of the image in `H \ G` of `Θ(box) · g₀` and `u₀ · (H ∩ Θ(box))`, with
  `Θ` the translation chart. `isOpen_orbitChart_image`: this image is open when `Θ(box)` is open.
  The proof uses that the quotient map `G → H \ G` is open.

## The slice integral over a coset

`lintegral_indicator_slice`: let `H` have measurable multiplication and let `μH` be a left and
right invariant measure on `H`. Let the box `V = sliceBox b p r r₀` have unique decomposition, let
`A ⊆ orbitChart '' V`, and let `f₀ ≥ 0` on `G` vanish off `Θ '' V` with
`f₀ (Θ v) = 1_A(C v) · φ((C v).2)` for `v ∈ V`, where `C` is the orbit chart. Then for every
`x ∈ G`

`∫⁻ u, 1_A(H x, u) φ(u) dμH = ∫⁻ a, f₀(a x g₀⁻¹) dμH(a)`.

Proof: if no point `a x g₀⁻¹` (`a ∈ H`) lies in `Θ '' V`, both sides vanish, because
`A ⊆ orbitChart '' V`. Otherwise `x g₀⁻¹ = c e^{-X₂}` with `c ∈ H` and `v₂ ∈ V`. By unique
decomposition, `a x g₀⁻¹ = (a c) e^{-X₂}` lies in `Θ '' V` exactly when `a c = e^{Y}` for a point
`v ∈ V` with transverse coordinate `X₂`, and then `(H x, u₀ e^{Y}) = C v`. Two changes of
variable match the integrals. On the right, the substitution `a ↦ a c`, by right invariance of
`μH`, turns `∫⁻ f₀(a x g₀⁻¹)` into `∫⁻ f₀(a e^{-X₂})`. On the left, the substitution `u = u₀ a`,
by left invariance of `μH`, turns `∫⁻ 1_A(H x, u) φ(u)` into `∫⁻ 1_A(H x, u₀ a) φ(u₀ a)`. The
two integrands then agree pointwise: `a e^{-X₂} ∈ Θ '' V` exactly when `(H x, u₀ a)` is the
image under `C` of the corresponding point of `V`.

## The measure of a set in the orbit chart

`measure_conjOrbitMap_image`: let `G` be locally compact and second countable, `H` closed, `μG`
a bi-invariant Haar measure on `G`, `μH` a left and right invariant, s-finite measure on `H`
that is finite on compact sets, and `ν` a measure on `H \ G` compatible with `μG` and `μH`
(`IsCompatible H μG μH ν` from
`Langlands.Analysis.Local.QuotientMeasure`), and let the box `V` have unique decomposition.
Assume that the translation chart agrees on `V` with a local homeomorphism and has nonzero
Jacobian there, that the conjugation chart is injective on `V`, and that both charts have Haar
chart densities `κ |det leftJacobian|` on `V` (`IsChartDensity`, from
`Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback`). Then every measurable
`A ⊆ orbitChart '' V` satisfies

`(ν ⊗ |D| μH)(A) = μG (conjOrbitMap '' A)`,

where `|D| μH = μH.withDensity (u ↦ |weylDenominator W u|)`.

Proof: `exists_measurable_comp_eq` transports the coordinate function
`F = 1_{C⁻¹ A} · |D(u₀ e^Y)|` through the translation chart to a measurable `f₀` on `G`
vanishing off `Θ '' V`. `Measure.prod_apply` and `lintegral_indicator_slice` write the left side
as `∫⁻ (H x), ∫⁻ a, f₀(a x g₀⁻¹) dμH dν`. The compatibility of `ν`
(`QuotientIntegration.lintegral_orbitKernel`) turns this into `∫⁻ f₀(y g₀⁻¹) dμG = ∫⁻ f₀ dμG`.
The chart density of `Θ` (`IsChartDensity.restrict_image_eq_map`) turns that into
`∫_{C⁻¹ A ∩ V} κ |D(u₀ e^Y)| |det L_Θ|`. By `det_leftJacobian_conjugationChart_eq`
(`det L_Ψ(v) = D(u₀ e^{Y}) · det L_Θ(v)`) this is `∫_{C⁻¹ A ∩ V} κ |det L_Ψ|`, which the chart
density of `Ψ` identifies with `μG (Ψ '' (C⁻¹ A ∩ V))`. Conjugation by `g₀` preserves `μG`, since
`μG` is left and right invariant, and gives `μG (conjOrbitMap '' A)`.

## Local pushforward

`exists_conjOrbitMap_pushforward`: let `H` be closed and commutative with
`IsAbelianLieSubgroup H W`, and let `ν` be compatible with `μG` and `μH`. Let `G` be locally
compact and second countable, and let `μG` be a bi-invariant Haar measure: finite on compact
sets, positive on nonempty open sets, and left and right invariant. Let `μH` be left and right
invariant, s-finite and finite on compacts. If
`u₀ ∈ H` has `weylDenominator W u₀ ≠ 0`, then every point `(H g₀, u₀)` has an open
neighbourhood `s` such that `conjOrbitMap` restricted to `s` is a measurable embedding and

`((ν ⊗ |D| μH).restrict s).map conjOrbitMap = μG.restrict (conjOrbitMap '' s)`.

Proof: the Jacobian of `Θ` at `0` is nonzero (`det_leftJacobian_translationChart_zero`), and
that of `Ψ` at `0` is `D(u₀)` times it. The inverse function theorem in `G`
(`exists_openPartialHomeomorph_of_det_ne_zero`) gives local homeomorphisms agreeing with `Θ` and
`Ψ` near `0`. `IsExpLieAlgebra.exists_isChartDensity_leftJacobian` gives the Haar chart
densities `κ |det L|` near `0`. Inside the intersection of these neighbourhoods, where also
`det L_Θ ≠ 0`, `exists_sliceBox_hasUniqueDecomposition` gives a box `V`. The patch is
`s = orbitChart '' V`, which is open. On `s` the conjugation map is `g₀⁻¹ Ψ(·) g₀` in the
coordinates, so it is injective and maps open subsets of `s` to open sets, since the conjugation
chart is a local homeomorphism. Hence it is a measurable embedding. `measure_conjOrbitMap_image`
gives the pushforward identity on measurable sets.

## Global formula

`continuous_weylDenominator`: `u ↦ weylDenominator W u` is continuous on `H`. In a basis of
`𝔤 / W` with chosen lifts `s_j ∈ 𝔤`, the matrix entries are
`(coordinate_i ∘ mkQ)(s_j - Ad(u⁻¹) s_j)`. They are continuous because `Ad(u⁻¹) s_j = u⁻¹ s_j u`
in `𝔸`.

`map_conjOrbitMap_eq_smul`: with the hypotheses of the local theorem (in particular `μG` is a
bi-invariant Haar measure), let `m > 0` be such that
every `conjOrbitMap z` with `D(z.2) ≠ 0` has exactly `m` preimages `z'` with `D(z'.2) ≠ 0`. Then

`(ν ⊗ |D| μH).map conjOrbitMap = m • μG.restrict (conjOrbitMap '' {z | D(z.2) ≠ 0})`.

Proof: the regular set `S = {z | D(z.2) ≠ 0}` is open by continuity of `D`. Its complement
`H \ G × {D = 0}` is null for `ν ⊗ |D| μH`, because the density vanishes there, so the measure
equals its restriction to `S`. The space `H \ G × H` is second countable, since `H \ G` is the
image of `G` under an open quotient map. `Langlands.Analysis.map_restrict_eq_smul_of_locally`
(module `Langlands.Analysis.OpenBranchPushforward`) combines the local patches of
`exists_conjOrbitMap_pushforward` with the fibre count.

## Origin

This is the classical Weyl integration formula for one Cartan subgroup, in the form used by
Harish-Chandra for real reductive groups: for regular `u` in a Cartan subgroup `H`, the map
`(H x, u) ↦ x⁻¹ u x` has Jacobian `|det (1 - Ad(u⁻¹)) on 𝔤 / 𝔥|`, and over the regular set its
fibres have the size of the real Weyl group of `H`. The Lean statements are for any closed
commutative subgroup with exponential Lie algebra. The fibre count is a hypothesis of the global
form, because it depends on the group. The Library proves a nonarchimedean analogue in
`Langlands.Analysis.Local.LieChartWeyl`. The derivation here works directly with the explicit
charts of `ConjugationJacobian` and the Haar chart densities of `HaarPullback`.

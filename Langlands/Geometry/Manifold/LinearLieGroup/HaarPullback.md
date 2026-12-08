# Haar measure in a smooth chart: the left-trivialized Jacobian

Setting: `𝔸` is a finite-dimensional real Banach algebra, `G` a subgroup of `𝔸ˣ` with
`h : IsExpLieAlgebra G 𝔤`, `b` a basis of `𝔤` indexed by `Fin d`, and `μ` a left Haar measure
on `G`. A map `Ψ : ℝᵈ → G` is differentiated as a map into `𝔸`.

## Definitions

- `leftJacobian b Ψ v : ℝᵈ →L[ℝ] ℝᵈ` sends `w` to the `b`-coordinates of
  `proj_𝔤 (Ψ(v)⁻¹ · DΨ(v) w)`, where `proj_𝔤 = subspaceProj 𝔤`. The projection makes the
  definition total; by `IsExpLieAlgebra.coe_leftJacobian` it does nothing when `Ψ` is
  differentiable at `v`, since then `Ψ(v)⁻¹ · DΨ(v) w` already lies in `𝔤`.
- `IsChartDensity μ Ψ V δ` says that `Ψ` pulls `μ` back to the density `δ` on `V`: for every
  measurable `S ⊆ V` on which `Ψ` is injective, `μ (Ψ '' S) = ∫⁻_S ofReal (δ v) dv`. It is
  stated for a measure on any measurable space `M`.

## Main results

- `IsExpLieAlgebra.exists_isChartDensity_leftJacobian` (**Haar measure in a `C¹` chart**): there
  is `κ > 0` such that for every open `V ⊆ ℝᵈ`, every `Ψ : ℝᵈ → G` that is `C¹` on `V` as a map
  into `𝔸`, and every `v₀ ∈ V`, there is an open `V' ⊆ V` containing `v₀` with
  `IsChartDensity μ Ψ V' (fun v => κ * |det (leftJacobian b Ψ v)|)`.
- `IsExpLieAlgebra.inv_mul_fderiv_mem` (tangent vectors lie in the Lie algebra): if `Ψ : E → G` is
  differentiable at `v` as a map into `𝔸`, then `Ψ(v)⁻¹ · DΨ(v) w ∈ 𝔤` for every `w`.
- `leftJacobian_eq_comp` (chain rule): if `Ψ = g · Ξ ∘ φ` near `v` for a fixed `g ∈ G`, `Ξ` is
  differentiable at `φ v` as a map into `𝔸`, and `φ` is differentiable at `v`, then
  `leftJacobian b Ψ v = leftJacobian b Ξ (φ v) ∘ Dφ(v)`. The differentiability hypotheses are
  needed: `leftJacobian` is defined through `fderiv`, which is `0` at points of
  nondifferentiability.
- `IsExpLieAlgebra.leftJacobian_prodExp_zero`: for the coordinates of the second kind
  `P = h.prodExp ⇑b`, `t ↦ ∏ᵢ exp (tᵢ bᵢ)`, the left-trivialized Jacobian at `0` is the identity.
- `IsExpLieAlgebra.density_eq_leftJacobian_prodExp`: let `B = ball 0 r` and `P = h.prodExp ⇑b`.
  Let `ρ : ℝᵈ → ℝ` be continuous on all of `ℝᵈ` and positive on `B`, and let `P '' B` be open.
  Let `W ⊆ G` be any set containing `P '' B` (openness of `W` is not assumed), and let
  `c : G → ℝᵈ` satisfy `c ∘ P = id` on `B` and `P ∘ c = id` on `W`, with `c` smooth in the
  exponential charts at every point of `W` (`Y ↦ c (g · exp Y)` is `C^∞` at `0` for `g ∈ W`).
  These are the data supplied by `exists_isChartDensity_prodExp`. If `IsChartDensity μ P B ρ`,
  then `ρ z = ρ 0 · |det (leftJacobian b P z)|` for every `z ∈ B`.

Calculus of chart densities: `IsChartDensity.mono`, `.congr_density`, `.congr_map`, `.mul_left`
(left translation, for a left-invariant measure on a group), `.comp` (reparametrization by a
differentiable `φ`, with density `δ ∘ φ · |det Dφ|`), `.eqOn` (two continuous nonnegative
densities of an injective chart on an open set agree). Auxiliary: `det_comp_clm`,
`IsExpLieAlgebra.prodExp_zero`, `IsExpLieAlgebra.contDiff_val_prodExp`,
`IsExpLieAlgebra.contDiffAt_comp_of_val` (a function smooth in the exponential charts at `Φ v`,
composed with a map `Φ` smooth at `v` as a map into `𝔸`, is smooth at `v`), and
`IsExpLieAlgebra.exists_isChartDensity_prodExp` (the coordinates of the second kind near `0`:
a radius `r > 0`, a local inverse `c` on an open `W` containing the image of `ball 0 r`, smooth in
the exponential charts, the openness of that image, and a continuous density, positive on the
ball, for images of measurable subsets of the ball).

## Proofs

`IsChartDensity.comp` is Mathlib's change of variables
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, together with the measurability of images
`measurable_image_of_fderivWithin`. `IsChartDensity.eqOn` compares the two set integrals on all
measurable subsets (`ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀`) and uses that continuous
functions equal almost everywhere on an open set agree there (`eqOn_open_of_ae_eq`).

`exists_isChartDensity_prodExp` combines the Library results
`IsExpLieAlgebra.exists_haar_density_prodExp` (a local inverse `c` of `P`, smooth in the
exponential charts) and `IsExpLieAlgebra.exists_prodExp_measure_real` (a smooth positive density
for images of open sets). The pushforward by `c` of `μ` restricted to the image of a smaller
ball and the measure with density `ρ` on that ball are finite and agree on open sets, a π-system
generating the Borel σ-algebra, so they agree on all measurable sets.

`density_eq_leftJacobian_prodExp`: fix `z ∈ B` and set `Ψ s = P z · P s`, `λ s = c (Ψ s)` and
`U = B ∩ Ψ⁻¹(P '' B)`, an open set containing `0`. By left invariance `Ψ` has density `ρ` on `U`;
since `Ψ = P ∘ λ` on `U`, reparametrization gives `Ψ` the density `ρ ∘ λ · |det Dλ|` there as
well. `Ψ` is injective on `U`, so the two continuous densities agree, and at `s = 0` (where
`λ 0 = z`) this reads `ρ 0 = ρ z · |det Dλ(0)|`. The chain rule applied to `Ψ = P ∘ λ` and to
`Ψ = P z · P` gives `leftJacobian b P z ∘ Dλ(0) = leftJacobian b P 0 = id`, so
`det (leftJacobian b P z) · det Dλ(0) = 1`.

`exists_isChartDensity_leftJacobian` takes `κ = ρ 0`. Given `Ψ`, `V` and `v₀`, write
`F v = Ψ(v₀)⁻¹ · Ψ v`, `φ = c ∘ F` and `V' = V ∩ F⁻¹(P '' B)`, so that `Ψ = Ψ(v₀) · P ∘ φ` on
`V'`. Reparametrization and left translation give `Ψ` the density
`ρ (φ v) · |det Dφ(v)|` on `V'`, which equals `ρ 0 · |det (leftJacobian b P (φ v))| · |det Dφ(v)|
= ρ 0 · |det (leftJacobian b Ψ v)|` by the previous result and the chain rule.

`inv_mul_fderiv_mem`: `F u = Ψ(v)⁻¹ · Ψ u` takes the value `1` at `v`, so near `v` it lies in the
image of the neighbourhood of `0` on which the exponential is a chart, and the local logarithm
`Y = exp⁻¹ ∘ F` takes values in `𝔤` there (`IsExpLieAlgebra.symm_mem_lie`). The local logarithm
has derivative the identity at `1` (`hasFDerivAt_expSymm_one`), so `DY(v) = Ψ(v)⁻¹ · DΨ(v)`. The
continuous linear map `q = id − proj_𝔤` vanishes on `𝔤`, hence `q ∘ Y` vanishes near `v` and
`q ∘ DY(v) = 0`; thus `DY(v) w = proj_𝔤 (DY(v) w) ∈ 𝔤`.

## Provenance

This is the classical description of Haar measure by a left-invariant volume form, written in
coordinates: a left-invariant top form is determined by its value at the identity, and its
pullback by a chart `Ψ` is the value at the identity composed with the left-trivialized
derivative `Ψ(v)⁻¹ DΨ(v)`, so `μ` has density `κ · |det (Ψ(v)⁻¹ DΨ(v))|` in any `C¹` chart.
The Lean proof does not use differential forms: it starts from the smooth positive density of
the Haar measure in coordinates of the second kind (J. Dixmier and P. Malliavin, *Factorisations
de fonctions et de vecteurs indéfiniment différentiables*, Bull. Sci. Math. (2) 102 (1978), §3,
proof of Theorem 3.1, step (3); in the Library, `IsExpLieAlgebra.exists_haar_density_prodExp` in
the module `HaarDensity` and `IsExpLieAlgebra.exists_prodExp_measure_real` in the module
`ProductHaarMeasure`) and identifies that density by left invariance and the change of variables
formula.

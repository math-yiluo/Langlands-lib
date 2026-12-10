# The Euler–Poincaré and Lefschetz densities on `K`

Module `Langlands.Representation.RealReductive.EulerPoincareMeasure`, namespace
`Langlands.RealReductive.RealReductiveGroup`. The module defines the Euler–Poincaré and
Lefschetz densities. Their restrictions to the maximal compact subgroup `K` give measures used
in the ordinary and twisted Euler–Poincaré trace identities and in Casimir regularization. It
contains definitions only.

## Definitions

Let `R : RealReductiveGroup 𝔸 G`, `𝔤 = R.lieAlgebra = 𝔨 ⊕ 𝔭` (`R.realKAlgebra`, `R.pSpace`,
complementary by `isCompl_realKAlgebra_pSpace`) and `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`.

- `complexPInclusion R : ℂ ⊗_ℝ 𝔭 →ₗ[ℂ] 𝔤_ℂ` is the complexified inclusion of `𝔭`
  (`LinearMap.baseChange` of `R.pSpace.subtype`).
- `complexPProjection R : 𝔤_ℂ →ₗ[ℂ] ℂ ⊗_ℝ 𝔭` is the complexified projection of `𝔤` onto `𝔭`
  along `𝔨` (`Submodule.projectionOnto`).
- `lefschetzDensity R F θF L : G → ℂ`, for a Hilbert representation `F` of `G`, a bounded
  operator `θF` on its space and a `ℂ`-linear map `L` of `𝔤_ℂ`, is
  `g ↦ tr(θF ∘ F(g)) · det(1 − P ∘ Ad(g⁻¹) ∘ L ∘ ι)`, with `ι = complexPInclusion`,
  `P = complexPProjection`, `Ad = R.complexAdjoint` and the determinant of the `ℂ`-linear
  endomorphism of `ℂ ⊗_ℝ 𝔭`. The trace is `LinearMap.trace`, so it is the trace of
  `θF F(g)` when `F` is finite-dimensional (and `0` otherwise).
- `eulerPoincareDensity R F` is `lefschetzDensity R F 1 1`:
  `g ↦ tr F(g) · det(1 − P ∘ Ad(g⁻¹) ∘ ι)`.

Only the values on `K` are used. For `k ∈ K`, `Ad(k)` preserves `𝔨_ℂ` and `𝔭_ℂ`, so
`P ∘ Ad(k⁻¹) ∘ ι` is the restriction of `Ad(k⁻¹)` to `𝔭_ℂ`; when `L` also preserves `𝔨_ℂ`
and `𝔭_ℂ`, the density at `k` is `tr(θ_F F(k)) det(1 − Ad(k⁻¹) L | 𝔭_ℂ)`. As `Ad(k)` is
orthogonal on `𝔭` for the trace form, `det(1 − Ad(k⁻¹) | 𝔭_ℂ) = det(1 − Ad(k) | 𝔭_ℂ)`, the form
of the design note. On all of `G` the projection `P` is needed: `Ad(g⁻¹)` need not preserve
`𝔭` (for `g = diag(2, 1/2)` in `SL_2(ℝ)` it does not).

The map `L` is the one applied to the Lie algebra arguments of cochains in
`HasTwistedEulerPoincare` (`c ↦ A ∘ c ∘ Λ^q L`). For the transport of structure by an
automorphism `θ` of `G` preserving `K`, with `A` intertwining the actions of `k` and of `θ(k)`,
it is the complexified differential of `θ⁻¹`; for an involution `θ`, the case of
`LefschetzFunctionStatement`, this is `dθ`. With
`L = d(θ⁻¹)` preserving `𝔨_ℂ` and `𝔭_ℂ` and `θ_F F(k) = F(θ k) θ_F` (so that `θ ↦ θ_F` extends
`F` to `K ⋊ ⟨θ⟩`), the density at `k ∈ K` is the alternating sum over `q` of the traces of
`k ⋊ θ` on `Λ^q 𝔭_ℂ^* ⊗ F` (`k ⋊ θ` acts on `𝔭_ℂ^*` by the transpose of
`(Ad(k) dθ)⁻¹ = d(θ⁻¹) Ad(k⁻¹)`, and `det(1 − AB) = det(1 − BA)`). With `L = dθ` for an
automorphism `θ` that is not an involution, the density is in general different: for
`SL_2(ℝ)`, `θ = Ad(k₀)` with `k₀ ∈ SO(2)` the rotation by `π/3`, `F` trivial and `k = k₀`,
`det(1 − Ad(k₀⁻¹) dθ | 𝔭_ℂ) = 0`, while `k₀ ⋊ θ` rotates `𝔭` by `4π/3` and its alternating
exterior trace is `3`.

## Mathematical origin

Let `(F, θ_F)` be finite-dimensional with `θ_F F(k) = F(θ k) θ_F`, `π` an admissible
representation on `V` with a bounded `I` such that `I π(k) = π(θ k) I`, and
`L = d(θ⁻¹)` preserving `𝔨_ℂ` and `𝔭_ℂ`, so that `Ad(k⁻¹) L = L Ad(θ(k)⁻¹)`. Then
`Φ_q : c ↦ (I ⊗ θ_F) ∘ c ∘ Λ^q L` maps the `K`-equivariant maps `Λ^q 𝔭_ℂ → V_K ⊗ F` (the
cochains of `H^q(𝔤, K; π ⊗ F)`) to themselves; it is the operator through which
`HasTwistedEulerPoincare` defines the twisted Euler–Poincaré number. Let
`E_q = Λ^q 𝔭_ℂ ⊗ F^∨` and let `U ⊂ V_K` be the sum of the isotypic subspaces of `V` for the
finitely many `K`-types occurring in some `E_q`. Since `π` is admissible, `U` is
finite-dimensional; since each `E_q` is isomorphic to its twist by `θ`, `I` preserves `U`.
Every `K`-equivariant map `Λ^q 𝔭_ℂ → V_K ⊗ F` corresponds to a `K`-equivariant map
`E_q → V_K` and so takes values in `U ⊗ F`. On the finite-dimensional space
`Hom(Λ^q 𝔭_ℂ, U ⊗ F)` the projection onto the `K`-equivariant maps is
`c ↦ ∫_K (π(k) ⊗ F(k)) ∘ c ∘ Λ^q Ad(k⁻¹) dk` (`dk` of mass one), and the trace of
`c ↦ A ∘ c ∘ B` is `tr A · tr B`. Hence the trace of `Φ_q` on the cochains is
`∫_K tr(I π(k) | U) · tr(θ_F F(k)) · tr Λ^q(Ad(k⁻¹) L | 𝔭_ℂ) dk`. Summing with the signs
`(−1)^q` and using `∑_q (−1)^q tr Λ^q M = det(1 − M)` gives
`∫_K tr(I π(k) | U) · h(k) dk` with `h = lefschetzDensity R F θF L`. As `h` is a finite sum of
matrix coefficients of the duals of the `E_q`, the operator `∫_K h(k) π(k) dk` on `V` is
`0` on the isotypic subspaces of the other `K`-types and has image in `U`, so this number is
the trace of the finite-rank operator `∫_K h(k) π(k) I dk` on `V`. The cochain spaces are
finite-dimensional, and the alternating sum of the traces of a cochain map equals that of the
maps it induces on cohomology; so the trace of `∫_K h(k) π(k) I dk` is the twisted
Euler–Poincaré number. For `θ = 1`, `I = 1`, `θ_F = 1` and `L = 1` the density is
`eulerPoincareDensity R F` and the number is `ep(𝔤, K; π ⊗ F)`. The traces are taken on `U`
throughout: for infinite-dimensional `V` the operators `π(k)` are not trace class.

This is the measure of the proof of Labesse 1991, Proposition 12. The identity on p. 615 reads
`∑_i (−1)^i tr(σ^* | H^i(𝔤, K; π ⊗ F_L^∨)) = ∫_K tr π(σk) · conj χ_{P,F_L}(σk) dk`, where
`χ_{P,F_L}` is the character of the virtual representation `∑_i (−1)^i Λ^i 𝔭 ⊗ F_L` of
`K ⋊ ⟨σ⟩`; the description of the measure on p. 616 writes the density `χ_{P,F_L}(σk)` without
the complex conjugation. Labesse's coefficient `F_L` is the dual of `F` here, where the
coefficients are `π ⊗ F` as in `RealReductiveGroup.eulerPoincare` and
`HasTwistedEulerPoincare`. With `F_L = F^∨` and `conj χ(x) = χ(x⁻¹)` for a character of the
compact group `K ⋊ ⟨σ⟩`, the weight `conj χ_{P,F^∨}(σk)` is the alternating sum of the traces
of `(σk)⁻¹` on `Λ^i 𝔭_ℂ ⊗ F^∨`, that is `tr(θ_F F(k)) det(1 − Ad(k⁻¹) d(σ⁻¹) | 𝔭_ℂ)`: the
density `lefschetzDensity` with `L = d(σ⁻¹)`.

## Examples

- `G = ℝ^×`, `K = {±1}`, `𝔤 = 𝔭 = ℝ`, `𝔨 = 0`. As `G` is abelian, `Ad` is trivial and
  `eulerPoincareDensity R F = 0`. For `θ(x) = x⁻¹` (`s = 1` in
  `LefschetzFunctionStatement`), the differential is `L = −1`, and a character
  `F = sgn^m` (so `F ∘ θ = F`) with `θ_F = ±1` has Lefschetz density
  `k ↦ θ_F sgn^m(k) · det(1 + 1 | ℂ) = 2 θ_F sgn^m(k)`.
- `G = ℂ^×`, `K = U(1)`, `𝔨 = iℝ`, `𝔭 = ℝ`. Again `eulerPoincareDensity R F = 0`. For
  `θ(z) = z̄⁻¹` (`s` the complex conjugation of `𝔸 = ℂ`), `θ` is the identity on `K` and `−1`
  on `𝔭`, and the Lefschetz density of a character `F` with `F ∘ θ = F` (that is,
  `F(z) = (z / |z|)^n`) and `θ_F = ±1` is `2 θ_F F(k)` on `K`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 12 and its proof, pp. 615–616 (the identity with weight `conj χ_{P,F}(σk)` on
  p. 615; the measure on `K`, written without the conjugation, on p. 616).

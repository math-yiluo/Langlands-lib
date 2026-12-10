# The twisted Euler–Poincaré principle

Module `Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`TwistedEulerPoincarePrincipleStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, and does not prove it. The module states the twisted
principle. Its density is `RealReductiveGroup.lefschetzDensity` in `EulerPoincareMeasure`.

## Statement

The data are those of `LefschetzFunctionStatement`, with the same binders:

- `s` an `AlgebraInvolution` of `𝔸` commuting with `†`, `θ : G →* G` with `θ(g) = s(g)⁻¹` in
  `𝔸ˣ`, and `dθ` a `ℂ`-linear map of `𝔤_ℂ` with `dθ(1 ⊗ X) = 1 ⊗ (−s(X))` (the complexified
  differential of `θ`);
- `F` a finite-dimensional Hilbert representation of `G` with Harish-Chandra module
  `(ρF, dF)`, `θF` a bounded operator with `θF F(g) = F(θ g) θF` and `θF² = 1`, and `θFK` its
  restriction to the `K`-finite vectors;
- `V` a Hilbert representation with `IsAdmissibleLC V.action K` whose Harish-Chandra module
  `(ρK, dρ)` has finite length, `I` a bounded operator with `I π(g) = π(θ g) I` and `I² = 1`,
  and `IK` its restriction to the `K`-finite vectors.

Then there is `e : ℂ` with

- `R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (IK ⊗ θFK) e`: `e` is the twisted Euler–Poincaré
  number `∑_q (−1)^q tr(IK ⊗ θFK | H^q(𝔤, K; π ⊗ F))`, for the action of `IK ⊗ θFK` on the
  cochains `c ↦ (IK ⊗ θFK) ∘ c ∘ Λ^q dθ`; and
- `HasTwistedTraceOn V.action K dk (R.lefschetzDensity F θF dθ) I e`: the operator

  `x ↦ ∫_K tr(θ_F F(k)) det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) π(k) I x dk`

  (`dk = R.maximalCompactHaar`, of mass one) is trace class with trace `e`.

The existential form is the one of `LefschetzFunctionStatement`, whose trace identity this
statement supplies with a measure on `K` in place of a function on `G`.

## Why it holds

Since `θ` is an involution, `dθ = d(θ⁻¹)` is the map of `HasTwistedEulerPoincare` for the
transport by `θ`, and it preserves `𝔨_ℂ` and `𝔭_ℂ` (`s` commutes with `†`). The complex
`Hom_K(Λ^q 𝔭_ℂ, V_K ⊗ F)` has finite-dimensional terms, and the alternating sum of the traces
of a cochain map on a finite complex of finite-dimensional spaces equals that of the maps it
induces on cohomology. The cochain map is `c ↦ (I ⊗ θ_F) ∘ c ∘ Λ^q dθ`. Every cochain takes
values in `U ⊗ F`, `U` the finite-dimensional sum of the isotypic subspaces of `V` for the
`K`-types of the `Λ^q 𝔭_ℂ ⊗ F^∨`, which `I` preserves. Computing the trace on `U ⊗ F` with
the projection `∫_K k dk` onto the `K`-equivariant maps gives
`∫_K tr(I π(k) | U) · tr(θ_F F(k)) · tr Λ^q(Ad(k⁻¹) dθ | 𝔭_ℂ) dk`. The alternating sum over `q`
of the last factor is `det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ)`, and the result is the trace of the
finite-rank operator `∫_K h(k) π(k) I dk`, `h = lefschetzDensity R F θF dθ`. The module
`EulerPoincareMeasure` gives the details of this computation.

## Examples

- `G = ℝ^×`, `K = {±1}`, `𝔭 = ℝ`, `s = 1`, `θ(x) = x⁻¹`, `dθ = −1`. For `F = sgn^m` with
  `θ_F = ±1` the density is `2 θ_F sgn^m(k)`. Let `π = sgn^{m'}` (the characters with an
  intertwiner `I` of `π` and `π ∘ θ` are those trivial on `ℝ_{>0}`; `I = ±1`). If `m' ≡ m`
  (mod 2), `H^0 = H^1 = ℂ`, and `I ⊗ θ_F` acts by `I θ_F` on `H^0` and by `−I θ_F` on `H^1`
  (the factor `Λ^1 dθ = −1`), so `e = 2 I θ_F`; the operator `(1/2) ∑_{k = ±1} 2 θ_F
  sgn^m(k) sgn^{m'}(k) I` is the same scalar `2 θ_F I`. If `m' ≢ m`, both sides are `0`.
- `G = ℂ^×`, `K = U(1)`, `s` the complex conjugation, `θ(z) = z̄⁻¹`, which is the identity on
  `K` and `−1` on `𝔭 = ℝ`. For the characters `F(z) = (z / |z|)^n` and `π(z) = (z / |z|)^{n'}`
  with `θ_F, I = ±1`, the density is `2 θ_F k^n`; both sides are `2 I θ_F` if `n' = −n` and
  `0` otherwise.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 12 and its proof, pp. 615–616. For an automorphism `σ` of finite order
  preserving `K` and an admissible representation `π` of `G ⋊ ⟨σ⟩` of finite length, p. 615
  gives `∑ (−1)^i tr(σ^* | H^i(𝔤, K; π ⊗ F_L^∨)) = ∫_K tr π(σk) conj χ_{P,F_L}(σk) dk`, with
  `χ_{P,F_L}` the character of the virtual representation `∑ (−1)^i Λ^i 𝔭 ⊗ F_L` of
  `K ⋊ ⟨σ⟩`; p. 616 describes the measure on `K` by the density `χ_{P,F_L}(σk)`, without the
  complex conjugation. Labesse's coefficient `F_L` is the dual of `F`; with `F_L = F^∨` the
  weight `conj χ_{P,F^∨}(σk)` is `tr(θ_F F(k)) det(1 − Ad(k⁻¹) d(σ⁻¹) | 𝔭_ℂ)`, which is the
  density of the statement for `σ = θ` (see `EulerPoincareMeasure`). Labesse's groups are of
  Harish-Chandra's class (§7, p. 615); the argument above uses only that `K` is compact and `π`
  admissible.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Proposition 3.7, p. 114, and its proof,
  pp. 114–115 (attributed there to Wallach and Labesse). On p. 114 the twisted cochain traces
  are written on `Hom_K(Λ^i 𝔭 ⊗ ξ^∨, ρ)`, `ξ` the coefficient (`F` here); p. 115 computes them
  by `trace(θ; Hom_K(V, W)) = ∫_K trace ρ(kθ) ξ_V(kθ) dk`, applied to `V = Λ^i 𝔭 ⊗ ξ^∨`, and
  writes `ep(θ, ρ ⊗ ξ) = ∫_K trace ρ(k, θ) Ψ(k, θ) dk`. With the normalized Haar measure,
  character orthogonality requires the weight to be the character of the dual of `V`, that is
  `ξ_V((kθ)⁻¹)`; for `V = Λ^i 𝔭_ℂ ⊗ F^∨` this gives the density of the statement.

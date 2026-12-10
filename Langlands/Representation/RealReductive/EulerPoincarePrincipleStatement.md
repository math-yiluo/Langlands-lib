# The Euler–Poincaré principle

Module `Langlands.Representation.RealReductive.EulerPoincarePrincipleStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`EulerPoincarePrincipleStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, and does not prove it. The module states the untwisted
principle. Its density is `RealReductiveGroup.eulerPoincareDensity` in
`EulerPoincareMeasure`.

## Statement

Let `K = R.maximalCompact` with its Haar measure of mass one `dk = R.maximalCompactHaar`
(Borel measurable structure `maximalCompactMeasurableSpace`). For

- a Hilbert representation `F` of `G` with `FiniteDimensional ℂ F.Space` and Harish-Chandra
  module `(ρF, dF)` (`IsHarishChandraModuleOf R F.toFrechet ρF dF`), and
- a Hilbert representation `V` of `G` with `IsAdmissibleLC V.action K` whose Harish-Chandra
  module `(ρ, dπ)` on the `K`-finite vectors has finite length
  (`(GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength`),

the proposition `HasTraceOn V.action K dk (R.eulerPoincareDensity F) (R.eulerPoincare ρ dπ ρF dF)`
holds: the operator

`π(μ_F) = ∫_K tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ) π(k) dk`

(integrated vectorwise, `HasIntegratedOperator`) is trace class, and its trace is the
Euler–Poincaré number `ep(𝔤, K; π ⊗ F) = ∑_q (−1)^q dim H^q(𝔤, K; π ⊗ F)` of
`RealReductiveGroup.eulerPoincare`.

The universe of `V` is the third universe parameter `w` and that of `F` the fourth, `w₂`, as
in `LefschetzFunctionStatement` and `EulerPoincareOrbitalStatement`.

## Why it holds

`H^q(𝔤, K; π ⊗ F)` is the cohomology of the complex `Hom_K(Λ^q 𝔭_ℂ, V_K ⊗ F)`, whose terms are
finite-dimensional for admissible `π`; the Euler characteristic of a finite complex of
finite-dimensional spaces equals that of its cohomology, so `ep(𝔤, K; π ⊗ F) =
∑_q (−1)^q dim Hom_K(Λ^q 𝔭_ℂ, V_K ⊗ F)`. For a finite-dimensional representation `E` of `K`
with character `χ_E`, `dim Hom_K(E, V_K)` is the trace of `∫_K χ_E(k⁻¹) π(k) dk`, the weight
being the character of the dual `E^∨` (for irreducible `E` this operator is `1 / dim E` times
the projection onto the `E`-isotypic part, which is finite-dimensional; it is `0` on the other
isotypic parts). For `E = Λ^q 𝔭_ℂ ⊗ F^∨`, `Hom_K(E, V_K) = Hom_K(Λ^q 𝔭_ℂ, V_K ⊗ F)` and
`χ_E(k⁻¹) = tr Λ^q Ad(k⁻¹) · tr F(k)`; the alternating sum over `q` of `tr Λ^q Ad(k⁻¹)` is
`det(1 − Ad(k⁻¹) | 𝔭_ℂ)`. Only finitely many `K`-types contribute, so `π(μ_F)` has finite
rank. The module `EulerPoincareMeasure` carries out the same computation for the twisted
operator.

## Examples

- `G = ℝ^×`, `K = {±1}`, `𝔭 = ℝ`. `Ad` is trivial, so the density and `π(μ_F)` are `0`. On
  the other side, for a character `π ⊗ F = sgn^m |x|^ν`, the complex
  `Hom_K(Λ^q 𝔭_ℂ, ℂ)` is `ℂ → ℂ` (multiplication by `ν`) if `m` is even, and `0` otherwise;
  in both cases `dim H^0 = dim H^1` and the Euler–Poincaré number is `0`, as it is for every
  finite-length `π` (a finite extension of characters).
- `G = ℂ^×`, `K = U(1)`, `𝔭 = ℝ`. Again the density is `0`, and for a character `χ` of `ℂ^×`
  the complex `Hom_K(Λ^q 𝔭_ℂ, χ)` is `ℂ → ℂ` when `χ` is trivial on `U(1)` and `0`
  otherwise, so the Euler–Poincaré numbers vanish.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  proof of Proposition 12, p. 615: `∑ (−1)^i tr(σ^* | H^i(𝔤, K; π ⊗ F_L^∨)) =
  ∫_K tr π(σk) conj χ_{P,F_L}(σk) dk` for admissible `π` of finite length, `χ_{P,F_L}` the
  character of `∑ (−1)^i Λ^i 𝔭 ⊗ F_L` (the description of the measure on p. 616 omits the
  complex conjugation). Labesse's coefficient `F_L` is the dual of `F`: here the coefficients
  are `π ⊗ F`, and with `F_L = F^∨` and `σ = 1` the weight `conj χ_{P,F^∨}(k)` is
  `tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ)` (see `EulerPoincareMeasure`). Labesse's groups are of
  Harish-Chandra's class (§7, p. 615); the argument above uses only that `K` is compact and `π`
  admissible.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), proof of Proposition 3.7, pp. 114–115
  (attributed there to Wallach and Labesse). On p. 114 the cochain spaces are written
  `Hom_K(Λ^i 𝔭 ⊗ ξ^∨, ρ)`, `ξ` the coefficient (`F` here); on p. 115 their (twisted)
  traces are computed by `dim Hom_K(V, W) = trace ρ(ξ_V dk)` and
  `trace(θ; Hom_K(V, W)) = ∫_K trace ρ(kθ) ξ_V(kθ) dk`, applied to `V = Λ^i 𝔭 ⊗ ξ^∨`. With
  the normalized Haar measure, character orthogonality requires the weight to be the character
  of the dual of `V`, that is `ξ_V(k⁻¹)` (and `ξ_V((kθ)⁻¹)` in the twisted formula); for
  `θ = 1` and `V = E = Λ^i 𝔭_ℂ ⊗ F^∨` this is the computation above.

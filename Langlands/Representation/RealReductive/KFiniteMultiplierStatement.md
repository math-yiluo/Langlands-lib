# Casimir multipliers on `R(𝔤, K)` and on bi-`K`-finite test functions

Module `Langlands.Representation.RealReductive.KFiniteMultiplierStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`KFiniteMultiplierStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with a Borel measurable structure on `G` (as the subgroup `⊤`),
and does not prove it. It is the entry S11.0 of the design note
`notes/representation/real-reductive-groups-design.md`, on which the existence of the
Euler–Poincaré functions (S10.5′), of the Lefschetz functions (S11.1) and of the index
function rests. Its objects are defined in the modules `KFiniteDistributionAlgebra`
(`R(𝔤, K)`, its action, the convolutions, the bi-`K`-finite test functions, the transport
`σ_*`) and `CasimirMultiplier` (Casimir forms and multipliers, `K · exp(𝔭_r)`).

## Statement

Let `K = R.maximalCompact`, `𝔤 = R.lieAlgebra = 𝔨 ⊕ 𝔭`, and write `a_α = M α a` and
`φ_α = M' α φ`. The hypotheses:

- **The automorphism.** `σ` is a `SmoothKAutomorphism` of `G` (smooth in both directions,
  `σ(K) = K`) that is the identity or satisfies `σ(g) = s(g)⁻¹` in `𝔸ˣ` for an
  `AlgebraInvolution` `s` of `𝔸` commuting with `†`, the involutions of
  `LefschetzFunctionStatement`. `D : 𝔤 → 𝔤` is `ℝ`-linear with `σ(exp X) = exp(D X)`: the
  differential of `σ` (`D = 1`, respectively `D X = −s(X)`).
- **The Casimir element.** `B` is a `CasimirForm` (symmetric, `Ad(G)`-invariant, negative
  definite on `𝔨`, positive definite on `𝔭`; hence nondegenerate, and `𝔨 ⊥ 𝔭` is not
  required) with `B(D X, D Y) = B(X, Y)`: the form of the design note's item S11.0; `Y` is a
  basis of `𝔤` and `s'` signs with `B(Yₐ, Y_b) = s'ₐ δₐ_b`, so that `Ω = R.casimir Y s' =
  ∑ₐ s'ₐ Yₐ²` is the Casimir element of `B`, and `hΩ` says that `Ω` lies in the centre
  `R.envelopingCenter` of `U(𝔤_ℂ)` (which holds for every invariant `B`). For an infinitesimal
  character `χ`, `χ(Ω)` is `χ ⟨Ω, hΩ⟩`.
- **The measure.** `μ` is a Haar measure on `G` (on the subgroup `⊤`).

Then there are, for every Casimir multiplier `α` (profile `h`, radius `r`, transform
`H_h = α.transform`), `ℂ`-linear maps
`M α : kFiniteDistributionAlgebra R → biKFiniteTestFunctions R` and
`M' α : biKFiniteTestFunctions R → biKFiniteTestFunctions R` such that:

- **(M1) Action on representations.** Let `V` be a Hilbert representation of `G` with
  `IsAdmissibleLC V.action K`, `(ρ, dπ)` its Harish-Chandra module on the `K`-finite vectors
  `V_K` (`IsHarishChandraModuleOf`), and `χ` an algebra character of the centre with
  `HasSpecifiedInfinitesimalCharacter R dπ χ`. Then
  - for `a ∈ R(𝔤, K)`, if `T = ∫_G a_α(g) V(g) dμ(g)` (`HasIntegratedOperator V.action ⊤ μ`),
    `x ∈ V_K` and `y = π(a) x` (`IsDistributionActionValue`), then `T x = H_h(χ(Ω)) y`;
  - for a bi-`K`-finite test function `φ`, if `T = π(φ)` and `T' = π(φ_α)` (integrated
    operators for `μ`), then `T' x = H_h(χ(Ω)) T x` for `x ∈ V_K`.

  `V` need not be irreducible: the hypothesis is that the centre acts by `χ`.
- **(M2) Equivariance.** For `a, b ∈ R(𝔤, K)`: `(b * a)_α = b * a_α` and
  `(a * b)_α = a_α * b` (`leftConvolution`, `rightConvolution`); for bi-`K`-finite `φ`, `ψ`:
  `ψ = b * φ` implies `ψ_α = b * φ_α`, and `ψ = φ * b` implies `ψ_α = φ_α * b`. For the
  transport: `(σ_* a)_α = a_α ∘ σ⁻¹` (`distributionTransport`), and `ψ = φ ∘ σ⁻¹` implies
  `ψ_α = φ_α ∘ σ⁻¹`. For Casimir multipliers `α`, `α'` and `w ∈ ℂ` with
  `H_{h'}(χ(Ω)) = (χ(Ω) − w) H_h(χ(Ω))` for every algebra character
  `χ : R.envelopingCenter →ₐ[ℂ] ℂ` (the condition `α̂'(χ) = (χ(Ω) − w) α̂(χ)` for all `χ` of
  the design note): `a_{α'} = Ω * a_α − w a_α` and `φ_{α'} = Ω * φ_α − w φ_α`, `Ω * ψ` the
  left convolution by the distribution `Ω` supported at `1` (`envelopingTestAction`). The
  quantifier is over the characters of the centre for the fixed group, not over all
  `z ∈ ℂ`: when `𝔤 = 0`, `Ω = 0` and the hypothesis only concerns `z = 0`.
- **(M3) Support.** For `a ∈ R(𝔤, K)`, `tsupport a_α ⊆ K · exp(𝔭_r)` (`cartanTube R B r`).
- **(M4) Approximation of `h dk`.** For every `w₀ ∈ ℂ` there are Casimir multipliers `α_j`,
  `j ∈ ℕ`, with radii tending to `0` and `H_{h_j}(χ(Ω)) = 1` for every `j` and every
  algebra character `χ` of the centre with `χ(Ω) = w₀` (that is, `α̂_j(χ) = 1` whenever
  `χ(Ω) = w₀`; when no character has `χ(Ω) = w₀`, as for `𝔤 = 0` and `w₀ ≠ 0`, this
  condition is empty), such that for every `K`-finite density `h` (`IsKFiniteDensity`), every
  `a ∈ R(𝔤, K)` whose operator is `densityOperator h` (`a = h dk`) and every smooth `B'` on
  `G`, `∫_G a_{α_j}(g) B'(g) dμ(g) → ∫_K h(k) B'(k) dk` (`dk = R.maximalCompactHaar`).

The maps may depend on all the data, `μ` included. In (M1), `π(a) x` is determined by
`IsDistributionActionValue` (multiply a matrix coefficient of the smooth vector `x` by a
cutoff function equal to `1` near `K`), and for `a = h dk` it is `∫_K h(k) π(k) x dk`
(`isDistributionActionValue_densityOperator`).

## Examples

- `G = ℝ^×`, `K = {±1}`, `𝔭 = ℝ`, `B(x, y) = 2 x y` (the form of `†`), so that `Ω = X² / 2`
  with `(X f)(x) = d/dt f(x e^t)|_{t=0}` and `Ω` acts by `ν² / 2` on `sgn^m |x|^ν`;
  `μ = dx / |x|`, so that `∫_{ℝ^×} φ(x) dμ(x) = ∑_{ε = ±1} ∫ φ(ε e^t) dt`. For the Dirac
  measures `a = δ_ε` (`h = 2 · 1_{ε}` on `K`), the function
  `a_α(ε' e^t) = [ε' = ε] √2 h(√2 t)` satisfies (M1): `π(a_α) = ∫ √2 h(√2 t) e^{ν t} dt ·
  π(ε) = ĥ(ν / √2) π(ε) = H_h(ν² / 2) π(a)` on `sgn^m |x|^ν`, and (M3): its support is in
  `{|t| ≤ r / √2} = K · exp(𝔭_r)`. For `w₀ ∈ ℂ` and `h_j` the profiles
  `c_j ψ(j x)` of one nonnegative even bump `ψ ≠ 0`, with `c_j` chosen so that
  `H_{h_j}(w₀) = (c_j / j) ∫ ψ(u) cosh(√w₀ u / j) du = 1` (possible for all large `j`),
  `c_j / j → 1 / ∫ ψ` and (M4) holds for `a = δ_ε`: `∫ a_{α_j} B' dμ → B'(ε)`.
- `G = ℂ^×`, `K = U(1)`, `μ = dk dt` for `z = k e^t`, and `Ω` acting by `(ν² + m²) / 4` on
  `z ↦ |z|^ν (z / |z|)^m` (`B(x, y) = 4 Re(x y)`). For `a = k^n dk`, `π(a)` is `1` on the
  characters with `m = −n` and `0` on the others, and `a_α(k e^t) = k^n g_n(t)` with
  `∫ g_n(t) e^{ν t} dt = H_h((ν² + n²) / 4)`: the right side is an even entire function of
  `√(ν² + n²)` with the Paley–Wiener bounds of type `r / 2`, so `g_n` is smooth with support
  in `[−r/2, r/2]`, and `a_α` has support in `K · exp(𝔭_r) = {|log |z|| ≤ r / 2}`.

## Sources

- J. Arthur, *A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983):
  Theorem III.4.2 and its proof, pp. 86–88 (for every `W`-invariant compactly supported
  distribution on `𝔥` and `K`-finite `f ∈ C_c^∞(G)`, a function `f_α` with
  `π(f_α) = α̂(χ_π) π(f)`, for groups satisfying Harish-Chandra's axioms of §I.1, p. 8);
  Corollary 4.3, p. 88 (the support bound (M3) for `K`-finite test functions); Corollary
  4.4, p. 88 (`α ↦ (f ↦ f_α)` is an algebra homomorphism into the endomorphisms of
  `C_c^∞(G, K)` commuting with the convolutions); the Paley–Wiener theorem, Theorem III.4.1,
  p. 85.
- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991):
  p. 610 (Arthur's multipliers for bi-`K`-finite functions on groups of Harish-Chandra's
  class); Proposition 4, p. 611 ((M1) for the measures `h dk` on `K`, proved by redoing
  Arthur's Theorem III.4.2); p. 616 (the use of the multipliers does not require `G`
  connected).
- The design note, item S11.0, lists which clauses these sources state: (M1) for
  distributions with derivatives and for reducible `π`, (M2), (M3) for distributions and
  (M4) are not stated there; the family of Casimir multipliers is contained in Arthur's
  (`ν ↦ H_h(⟨ν, ν⟩ − ⟨ρ, ρ⟩)` is a `W`-invariant Paley–Wiener function of the same radius).

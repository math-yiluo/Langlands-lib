# Twisted Euler–Poincaré functions on `GL_n(ℂ)` with their twisted orbital integrals

Module `Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`TwistedEulerPoincareFunctionStatement n`, and does not prove it. It is the case `GL_n(ℂ)` of
the entry S11.1 of the design note `notes/representation/real-reductive-groups-design.md`
(WP11): one function has the twisted trace identity (i) of the general statement
`LefschetzFunctionStatement` together with the twisted orbital integrals (ii) and (iii). It
uses the vocabulary of the consumer module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`
(namespace `Langlands.Shimura.ClozelRealPlace`): `ComplexGroup n = (Unit → M_n(ℂ))ˣ`,
`IsTestFunction`, `IsBiFinite`, `IsRegular`, `IsElliptic`, `OrbitMeasures`,
`twistedCentralizerLie` and `HasTrace`, with `twistedCentralizer` and
`twistedOrbitalIntegral` from `Langlands.TraceFormula`.

## Statement

- **The involution.** `σ : AlgebraInvolution ℝ (MatrixAlgebra n)` is given by a Hermitian
  matrix `J` (`star J = J`) as `σ(X) = J X* J`. Since `σ` is an involution, `J² = 1`
  (`σ²(X) = J² X J²` for all `X`, so `J²` is a positive scalar whose square is `1`); the
  signature matrices `diag(1, …, 1, −1, …, −1)` are the cases used, among them
  `compactInvolution n` (`J = 1`) and `noncompactInvolution n`. The involution of
  `GL_n(ℂ)` is `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`), the norm is
  `N δ = δ θ(δ)` (`σ.twistedNorm δ`), and `δ'` is a twisted conjugate of `δ` when
  `δ' = x⁻¹ δ θ(x)`.
- **The group structure.** `R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)` is a
  structure of linear real reductive group on `GL_n(ℂ)` with `R.toUnits g = g` and `†` the
  conjugate transpose (`R.dagger = compactInvolution n`), so that `K = R.maximalCompact` is
  `U(n) = (compactInvolution n).unitary`. The Library has no such structure on
  `ComplexGroup n` (its `GL_n(ℂ)` instance lives on `Matrix`), so the statement quantifies
  over all of them; the conclusion depends on `R` only through `K`, `𝔤_ℂ` and the
  cohomology. The `ℂ`-linear map `dθ : 𝔤_ℂ → 𝔤_ℂ` satisfies `dθ(1 ⊗ X) = 1 ⊗ Y` whenever
  `X, Y` lie in the real Lie algebra and `Y = −σ(X)`; this determines `dθ`, the
  complexified differential of `θ`.
- **The coefficients.** `F` is a finite-dimensional continuous representation of `GL_n(ℂ)` (a
  `HilbertRepresentation` with finite-dimensional space), `(ρF, dF)` its Harish-Chandra
  module, and `θ_F` a bounded operator with `θ_F F(g) = F(θ g) θ_F` and `θ_F² = 1`, so that
  `(F, θ_F)` is a representation of `GL_n(ℂ) ⋊ ⟨θ⟩`; `θ_FK` is its restriction to the
  Harish-Chandra space.
- `μG` is a Haar measure on `GL_n(ℂ)` and `W` a neighbourhood of `U(n)`.

Then there is `φ : GL_n(ℂ) → ℂ` with `IsTestFunction` (compact support and a smooth function
of the matrix entries), bi-`U(n)`-finite (`IsBiFinite`: the translates `g ↦ φ(k g k')`,
`k, k' ∈ U(n)`, span a finite-dimensional space) and `tsupport φ ⊆ W`, such that:

1. **Twisted traces.** For every admissible Hilbert representation `ρ` of `GL_n(ℂ)` whose
   Harish-Chandra module `(ρK, dρ)` has finite length, and every bounded operator `I` with
   `I ρ(g) = ρ(θ g) I` and `I² = 1`, with restriction `IK` to the Harish-Chandra space, there
   is `e : ℂ` with `R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (IK ⊗ θ_FK) e` and
   `HasTrace ρ.action μG φ I e`. That is, `ρ(φ) I = ∫ φ(g) ρ(g) I dμG(g)` is trace class
   with trace `ep(θ, ρ ⊗ F; I, θ_F) = ∑_q (-1)^q tr(θ^{(q)} | H^q(𝔤, K; ρ ⊗ F))`, where
   `θ^{(q)}` is induced by the cochain map `c ↦ (I ⊗ θ_F) ∘ c ∘ Λ^q dθ` (module
   `Langlands.Representation.RealReductive.Cohomology`; for the involution `θ`,
   `dθ = d(θ⁻¹)`).
2. **Non-elliptic norms.** For every `δ` whose norm `N δ` is regular (its characteristic
   polynomial is separable) and not elliptic (some eigenvalue has absolute value `≠ 1`),
   and for all orbit measures `O` (any density `c`, a Haar measure on the twisted
   centralizer `{x | x⁻¹ δ θ(x) = δ}` and the compatible quotient measure), the twisted
   orbital integral `∫ φ(x⁻¹ δ θ(x)) dẋ` over the quotient is `0`.
3. **Elliptic norms.** For every `δ` whose norm is regular and elliptic, and all orbit
   measures `O` whose centralizer measure has total mass `m`,
   `m · O_{δθ}(φ) = tr(F(δ) θ_F)`. The twisted centralizer of such a `δ` is a compact torus,
   so `m` is finite and positive; for the centralizer measure of mass one the twisted
   orbital integral is `tr(F(δ) θ_F)`. The product `m · O_{δθ}(φ)` is
   `∫_{GL_n(ℂ)} φ(x⁻¹ δ θ(x)) dμG(x)` and depends on neither the density `c` nor the
   centralizer measure.

The coefficients are those of the cohomology `H^*(𝔤, K; ρ ⊗ F)`: for an irreducible `F` the
traces live at the infinitesimal character of `F^∨`, and the value in 3 is the twisted trace
of `F`, not of `F^∨`. A reducible `F`, which the statement allows, can give non-zero traces
at several infinitesimal characters, one for each `θ_F`-stable constituent (section
*Derivation*, first item). The design note checks this, and the sign of the extension `θ_F`, against `n = 1`.

## Sources

- Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), §7,
  Proposition 12, printed p. 615, and its proof, pp. 615–616: for `G` of Harish-Chandra's
  class (here `GL_n(ℂ)`, connected), an automorphism `α` of finite order preserving `K` and
  a finite-dimensional representation `E` of `G ⋊ ⟨α⟩`, a function `f_{α,E} ∈ C_c^∞(G)` with
  `tr(π(α) π(f_{α,E})) = ∑_i (-1)^i tr(α* | H^i(𝔤, K; π ⊗ Ě))` for every admissible
  representation `π` of finite length of `G ⋊ ⟨α⟩`. This is property 1 with `α = θ`,
  `π = (ρ, I)` and `E = F^∨`, so that `Ě = F`. Labesse's measure on `K` has density
  `conj χ_{P,E}(k ⋊ θ)`, the complex conjugate of the character of `K ⋊ ⟨θ⟩` displayed in the
  computation of printed p. 615 (the shorthand of p. 616 drops the conjugation bar); with
  `E = F^∨` it is
  `μ_F = tr(F(k) θ_F) · det(1 − Ad(k ⋊ θ) | 𝔭) dk`, and his multiplier is normalized by
  `α̂(χ_{F^∨}) = 1`. Proposition 4 (printed p. 611) gives the smooth, compactly supported,
  bi-`K`-finite regularization of `μ_F`.
- Clozel–Labesse, *Orbital integrals and distributions*, in *On certain L-functions*, Clay
  Math. Proc. 13 (2011), pp. 107–115. The setting (§1–2, printed pp. 107–108) is the group of
  real points of a connected reductive group over `ℝ` with an automorphism `θ` of finite order
  defined over `ℝ` and a `θ`-invariant maximal compact subgroup `K`; `GL_n(ℂ)`, the real
  points of the restriction of scalars of `GL_n`, with this `θ` and `K = U(n)`, is an
  instance. §3 (printed pp. 110–112), for an irreducible `θ`-stable `F` with a chosen
  extension to `G ⋊ ⟨θ⟩`: the measure `μ_F` on `K ⋊ θ` with density
  `det(1 − δ | 𝔭) tr F(δ)` for the normalized Haar measure of `K`, whose traces are the
  twisted Euler–Poincaré numbers of `π ⊗ F`, the convention of property 1; Lemma 3.1
  (printed p. 111): either `μ_F = 0` or every `θ`-regular `δ ∈ K ⋊ θ` has a compact abelian
  stable centralizer in `K` (Assumption 2.1); Lemma 3.2 (printed p. 111): the twisted
  orbital integrals of the regularization `(μ_F)_α`, `α̂(λ_{F̌}) = 1`, do not depend on the
  multiplier, proved by the density theorem of Kottwitz–Rogawski with Delorme–Mezo;
  Proposition 3.3 (printed p. 112), under its hypothesis that the Lefschetz numbers are not
  identically zero, which its proof uses only through Lemma 3.1, to have Assumption 2.1
  (printed p. 108): at a `θ`-regular `δ` the twisted orbital integral
  over `I_δ \ G` is `vol(I_{δ₁} \ K) tr F(δ₁)` if `δ` has a twisted conjugate
  `δ₁ ∈ K ⋊ θ`, and `0` otherwise, where `I_δ` is the stable twisted centralizer; no
  connectedness of centralizers is assumed. §5, Theorem 5.1 (printed pp. 113–114), is the
  case `H = U(p, q)`, with `F = E ⊗ E` on which `g` acts by `E(g) ⊗ E(θ(g))` and the
  extension of `θ` is the flip of the two factors, so that `tr(F(δ) θ_F) = tr E(N δ)`.
- Clozel–Labesse, *Changement de base pour les représentations cohomologiques de certains
  groupes unitaires*, Appendice A of Labesse, Astérisque 257 (1999), Théorème A.1.1, printed
  p. 121, is the earlier form, for trivial coefficients and connected stable centralizers;
  §4 of the paper of 2011 corrects its signs at singular elements, which the statement does
  not use.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991): §3.2, printed p. 110, the involution
  `θ` of `GL_n(ℂ)` attached to a unitary group and the action
  `θλ(X) = (I_θ ⊗ θ_ξ)(λ(θX))` on cochains, which is the cochain map of property 1; p. 125,
  the remark that for non-trivial `ξ` the twisted orbital integrals at points of elliptic
  regular norm are, up to a sign, the character of the representation of the unitary group
  to which `ξ` descends, evaluated at the norm.

## Derivation

The statement combines these results as follows.

- **Reduction to irreducible `F`.** The three properties are additive along
  `θ_F`-stable filtrations of `F`. The long exact cohomology sequence commutes with the
  twisted operators, and the alternating sum of the traces of an endomorphism of an exact
  sequence of finite-dimensional spaces is `0`. Twisted traces `tr(F(δ) θ_F)` also add. The
  socle filtration of `F` is `θ_F`-stable. On each graded piece, an isotypic component of
  an irreducible `F_i ≅ F_i ∘ θ` splits into copies of `(F_i, ±θ_i)` for one extension
  `θ_i` with `θ_i² = 1`. A pair of isotypic components exchanged by `θ_F` contributes `0`
  to both sides. So `φ` is a signed sum of the functions of irreducible `(F_i, θ_i)`, each
  with one infinitesimal character. The function of such an `F` is `(μ_F)_α` for a
  multiplier `α` with `α̂(χ_{F^∨}) = 1`.
- **Support (the condition `tsupport φ ⊆ W`; derived).** A multiplier given by a
  Paley–Wiener function of exponential type `r` moves supports by at most `r`, so `(μ_F)_α`
  is supported in `U(n) · exp(𝔭_r)`, inside `W` for small `r`. This is the support clause
  (M3) of the multiplier item S11.0 of the design note, applied to `μ_F`; Arthur, *A
  Paley-Wiener theorem for real reductive groups*, Acta Math. 150 (1983), Theorem III.4.2
  (printed pp. 86–88) and Corollary 4.3 (printed p. 88; Corollary 4.4, on the same page, is
  the multiplier algebra homomorphism), prints the support bound for `K`-finite
  functions only.
- **Twisted traces (1).** Labesse's Proposition 12, with `E = F^∨`.
- **Regular points.** If `N δ` has a separable characteristic polynomial, its centralizer in
  `GL_n(ℂ)` is a maximal torus, and the twisted centralizer `{x | x⁻¹ δ θ(x) = δ}` is the
  group of real points of a torus of a unitary group, connected; it is the stable twisted
  centralizer `I_δ` of Clozel–Labesse, and `δ` is `θ`-regular in their sense. So their
  orbital integral over `I_δ \ GL_n(ℂ)` is the twisted orbital integral of the statement.
- **Meeting `U(n)`.** If `δ = x⁻¹ k θ(x)` with `k ∈ U(n)`, then
  `N δ = x⁻¹ k θ(k) x` is conjugate into `U(n)`, so `N δ` is elliptic. Conversely, if `N δ`
  is regular and elliptic, `I_δ` is a compact torus containing `N δ = (δ ⋊ θ)²`, so the
  closed subgroup of `GL_n(ℂ) ⋊ ⟨θ⟩` generated by `I_δ` and `δ ⋊ θ` is compact. It lies in a
  conjugate of the maximal compact subgroup `U(n) ⋊ ⟨θ⟩`, so `δ` is twisted conjugate to a
  point of `U(n)`.
- **Values (2), (3).** If `μ_F = 0`, then `φ = 0`, and its traces, the twisted
  Euler–Poincaré numbers, are `0`; at `δ = k ∈ U(n)` with regular elliptic norm, `I_k` is a
  compact torus with Lie algebra in `𝔨`, so `Ad(k ⋊ θ)` fixes no non-zero vector of `𝔭`
  and `det(1 − Ad(k ⋊ θ) | 𝔭) ≠ 0`, whence `tr(F(k) θ_F) = 0`. Otherwise, Assumption 2.1
  holds at every `θ`-regular `δ ∈ U(n)`, whose norm is regular and elliptic (item *Meeting
  `U(n)`*): `I_δ` is a compact torus, and its Lie algebra, the fixed space of
  `Ad(δ ⋊ θ)`, lies in `𝔨`, so `I_δ ⊂ U(n)`. So the computation of Proposition 3.3 applies
  without its non-vanishing hypothesis, which its proof uses only to have Assumption 2.1,
  and Lemma 3.2 lets the computation of Proposition 3.3 apply to the
  function `φ` of property 1. With `vol(U(n)) = 1`,
  `vol(I_{δ₁} \ U(n)) = 1 / vol(I_{δ₁})`, so with the previous items
  `vol(I_δ) · O_{δθ}(φ) = tr(F(δ₁) θ_F)` when `N δ` is elliptic and `O_{δθ}(φ) = 0`
  otherwise. Finally `tr(F(δ₁) θ_F) = tr(F(δ) θ_F)`, because
  `F(x⁻¹ δ θ(x)) θ_F = F(x)⁻¹ F(δ) θ_F F(x)`.

The independence of the multiplier has a second route in the design note (S11.1, step 1),
in two steps, for an irreducible `F` with `χ = χ_{F^∨}`. First, `(Ω − χ(Ω)) μ_F` is a
finite sum of twisted commutators `a * b − b * θ_*(a)` with `a, b` in the Hecke algebra
`R(𝔤, K)` of `K`-finite distributions supported on `K`. Second, a Casimir multiplier with
`α̂(χ) = 0` factors as `α = (Ω − χ(Ω)) β`, and the compatibility (M2) of multipliers with
convolution by `R(𝔤, K)` writes `(μ_F)_α` as a finite sum of mixed twisted commutators
`a * ψ − ψ * θ_*(a)` with `a ∈ R(𝔤, K)` and `ψ = b_β ∈ C_c^∞(G)`. Twisted orbital
integrals vanish on such terms. The regularization itself is a smooth function and is not
a sum of twisted commutators of distributions supported on `K`. That route needs no density
theorem, and its inputs are listed in the design note.

## Use

The function `φ = φ^EP` is the function of the real place `GL_n(ℂ)` in the association
statement S11.7 of the design note, which multiplies it by an explicit scalar to obtain the
consumers `NoncompactPlacePair n` and `CompactPlacePair n`.

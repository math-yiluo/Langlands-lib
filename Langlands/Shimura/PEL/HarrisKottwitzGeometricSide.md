# The geometric side of the trace formula for the Harris similitude group

Module `Langlands.Shimura.PEL.HarrisKottwitzGeometricSide`, namespace
`Langlands.Shimura.KottwitzGlobal`. It contains definitions only, no propositions.

Let `σ` be an involution of a finite-dimensional `ℚ`-algebra `A` and `G` its similitude group,
with real points `σ.Points ℝ`, finite-adelic points `σ.FiniteAdelicPoints` and rational points
`σ.similitudes`. R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §4, printed p. 660, applies the trace formula
(4.1) to the compact quotient `G(ℚ) A_G(ℝ)⁰ \ G(𝔸)`, where `A_G` is the maximal `ℚ`-split torus
in the center of `G` and `G/A_G` is anisotropic over `ℚ`. Its test functions `f` are smooth on
`G(𝔸)`, have support compact modulo `A_G(ℝ)⁰` and transform under `A_G(ℝ)⁰` by the central
character of the coefficient system. Its geometric side is

`∑_γ τ(G_γ) O_γ(f)`,

summed over representatives `γ` of the conjugacy classes of `G(ℚ)`, with `G_γ` the centralizer
of `γ`, `τ(G_γ)` its Tamagawa number and `O_γ` the orbital integral of `f` over the conjugacy
class of `γ` in `G(𝔸)`. This module sets up that sum for test functions `f = f_∞ ⊗ φ` in the
form

`∑_γ vol(Γ_γ \ C_γ) O_γ(f)`,

where `C_γ` is the centralizer of `γ` in the quotient of `G(𝔸)` by the positive real scalars
and `Γ_γ` is its intersection with the image of `G(ℚ)` (see below for how this form realizes
`τ(G_γ)`). The definitions take arbitrary functions `f_∞` and `φ`; Kottwitz's smoothness,
support and covariance conditions are not part of them.

## The quotient by the positive real scalars

`G(𝔸) = G(ℝ) × G(𝔸_f)`, and the Library's `KottwitzReal.splitCentreEquiv` factors
`G(ℝ)` as the positive real scalars `r · 1` (`r > 0`) times the slice
`G₁ = KottwitzReal.normOne σ`, on which `|ν| = 1` for the similitude multiplier `ν`. So the
quotient of `G(𝔸)` by the embedded positive real scalars is realized as `G₁ × G(𝔸_f)`.

In the Harris CM setting, where `A` is a central simple algebra over a CM field `F` and `σ` is
an involution of the second kind, the center of `G` is the torus of `z ∈ F^×` with
`z σ(z) ∈ ℚ^×`, whose maximal split subtorus is the scalar `G_m`; there the positive real
scalars are `A_G(ℝ)⁰` and the quotient is Kottwitz's `A_G(ℝ)⁰ \ G(𝔸)`. For a general
algebra with involution this identification fails: for `A = ℚ × ℚ` with `σ` swapping the
factors, `G` is the split torus `G_m²`, whose `A_G(ℝ)⁰` is two-dimensional.

- `normalizedHom σ : G(ℝ) →* G₁` is the projection `g ↦ (scale g)⁻¹ g` along the positive
  scalars (`normalizedHom_apply`: it is `KottwitzReal.normalized σ`).
- `QuotientPoints σ` is `G₁ × G(𝔸_f)` with the product group and topology and its Borel
  σ-algebra; it is a topological group when `A` is finite over `ℚ`.
- `rationalPoint σ : G(ℚ) →* QuotientPoints σ` is `γ ↦ (normalized γ_∞, γ_f)`, and
  `rationalSubgroup σ` is its image.
- `centralizer σ γ`, written `C_γ`, is the centralizer of `rationalPoint σ γ` in
  `G₁ × G(𝔸_f)` (as `TraceFormula.twistedCentralizer` for the identity automorphism), and
  `rationalCentralizer σ γ`, written `Γ_γ`, is its intersection with `rationalSubgroup σ`, the
  image of `G(ℚ)`. Since `G(ℚ) → G(𝔸_f)` is injective, `Γ_γ` is the image of the rational
  centralizer `G_γ(ℚ)`.

## The test function on an orbit

For `f_∞ : G(ℝ) → ℂ`, `φ : G(𝔸_f) → ℂ` and `γ ∈ G(ℚ)`,
`orbitTest σ f_∞ φ γ w = f_∞(scale(γ_∞) · w_∞) φ(w_f)` on `w ∈ G₁ × G(𝔸_f)`. Here `scale(γ_∞)`
is the positive scalar `√|ν(γ_∞)|` (`KottwitzReal.scale`, embedded by
`KottwitzReal.scalarPoint`). Since this scalar is central, at `w = z⁻¹ (rationalPoint γ) z`
the value is `(f_∞ ⊗ φ)(z⁻¹ γ z)`, with `γ` taken in `G(ℝ) × G(𝔸_f)`. So the orbital integral of
`orbitTest σ f_∞ φ γ` at `rationalPoint σ γ` is Kottwitz's `O_γ(f_∞ ⊗ φ)` on the quotient.

## Measures and the geometric side

- `IsProductHaar σ μ₁ K μ_H`: `μ_H` is a left and right invariant Haar measure on
  `G₁ × G(𝔸_f)` with `μ_H(B × K) = μ₁(B)` for every Borel `B ⊆ G₁`. For a compact open `K`, this
  is the product of `μ₁` and the Haar measure of `G(𝔸_f)` that gives `K` volume one.
- `GeometricSide σ μ_H f_∞ φ` is a structure holding representatives and measures for the
  geometric side, in the form of the Library's
  `Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaStatement`:
  - `count` and `rep : Fin count → G(ℚ)`, pairwise non-conjugate in `G(ℚ)` (`distinct`);
  - `covers`: every `γ ∈ G(ℚ)` with `orbitTest σ f_∞ φ γ` nonzero somewhere on the orbit
    of `rationalPoint σ γ` is conjugate to some `rep i`;
  - a right-invariant measure on each `centralizer σ (rep i)`, finite on compacts and positive
    on open sets;
  - quotient measures on `C_γ \ (G₁ × G(𝔸_f))` and on `Γ_γ \ C_γ` (Borel left coset
    spaces), compatible (`QuotientIntegration.IsCompatible`) with `μ_H` and the centralizer
    measure, and with the centralizer measure and the counting measure on `Γ_γ`.
- `GeometricSide.value S` is
  `∑_i vol(Γ_{γ_i} \ C_{γ_i}) · O_{γ_i}(orbitTest σ f_∞ φ γ_i)`. The volume is the total mass
  of the quotient measure on `Γ_{γ_i} \ C_{γ_i}`, converted to a real number by
  `ENNReal.toReal`, so it is `0` if the mass is infinite. `O` is the Library's
  `TraceFormula.orbitalIntegral` for the quotient measure on `C_{γ_i} \ (G₁ × G(𝔸_f))`, a
  Bochner integral, so it is `0` if the orbit function is not integrable. These total
  operations are the classical volume and orbital integral when the volume is finite and the
  orbit function is integrable, as in Kottwitz's compact case.

Relation to `τ(G_γ)`. Multiplying the measure on `C_γ` by `c > 0` multiplies the compatible
measure on `Γ_γ \ C_γ` by `c` and the compatible measure on `C_γ \ (G₁ × G(𝔸_f))` by `c⁻¹`, so
each term `vol(Γ_γ \ C_γ) O_γ` does not depend on that choice. Since the positive scalars are
central, `C_γ` is the quotient of `G_γ(𝔸)` by them.

Assume now the Harris CM setting above with `A` a division algebra. Then `G/A_G` is anisotropic
over `ℚ`, so every `γ ∈ G(ℚ)` is semisimple, and its centralizer `G_γ` is connected reductive
(the derived group of `G` is simply connected). Every `ℚ`-split torus of `G_γ` maps trivially to
the anisotropic group `G/A_G`, so it lies in `A_G`; hence `A_{G_γ} = A_G`. The positive scalars
`A_G(ℝ)⁰` therefore give a direct-product factorization `G_γ(𝔸) = A_G(ℝ)⁰ × G_γ(𝔸)¹`, which
identifies `C_γ` with `G_γ(𝔸)¹`. Transport to `C_γ` the canonical Tamagawa measure of
`G_γ(𝔸)¹` (the canonical measures are those of Kottwitz, *Stable trace formula: elliptic
singular terms*, Math. Ann. 275 (1986), §9.1, printed pp. 391–392). Then the volume compatible
with the counting measure on `Γ_γ` is `vol(G_γ(ℚ) \ G_γ(𝔸)¹) = τ(G_γ)`, which is finite, and
`O_γ` is Kottwitz's orbital integral on `A_G(ℝ)⁰ \ G(𝔸)` for `μ_H`. In this case
`GeometricSide.value` is Kottwitz's geometric side `∑_γ τ(G_γ) O_γ(f)` for `μ_H`.

Without these hypotheses the comparison can fail, even when the positive scalars are
`A_G(ℝ)⁰`: if `G_γ` has a `ℚ`-split central torus larger than `A_G`, then `Γ_γ \ C_γ` has
infinite volume (it maps onto a nontrivial group `ℝ_{>0}^k`), and `toReal` gives `0` rather than
`τ(G_γ)`.

## Finite-adelic test functions

Fix a prime `p₀` and the decomposition `G(𝔸_f) = G(ℚ_{p₀}) × G(𝔸_f^{p₀})` of
`KottwitzUnramified.localSplit`.

- `splitLocalTest σ p₀ K^{p₀} f` is `x ↦ f(x_{p₀}) 1_{K^{p₀}}(x^{p₀})` for a rational Hecke
  element `f ∈ H(G(ℚ_{p₀}), L_p)`, read as a finitely supported function on `G(ℚ_{p₀}) / L_p`.
  For the Haar measure giving `L_p × K^{p₀}` volume one it acts on vectors fixed by
  `L_p × K^{p₀}` as `f` acts through `G(ℚ_{p₀}) → G(𝔸_f)`.
- `heckeConvolution ι h Φ` is `x ↦ ∑_{yK} ι(h(yK)) Φ(y⁻¹ x)` for a Hecke element
  `h ∈ H(G(𝔸_f), K)` over a commutative ring `R`, a ring map `ι : R → ℂ` and `Φ : G(𝔸_f) → ℂ`;
  the coset representatives `y` are chosen with `Quotient.out`. For a left `K`-invariant `Φ`
  the sum does not depend on that choice, and for the Haar measure giving `K` volume one it is
  the convolution `h * Φ`.

## Origin

The quotient `A_G(ℝ)⁰ \ G(𝔸)`, the trace formula on it and its geometric side are those of
Kottwitz 1992, §4, printed p. 660, formula (4.1), registered as
`kottwitz-1992-lambda-adic-simple-shimura`. The canonical measures behind `τ(G_γ)` are those
of Kottwitz 1986, §9.1, registered as `kottwitz-1986-elliptic-singular-terms`. The
realization of the quotient as `G₁ × G(𝔸_f)`, the function `orbitTest` and the finite-adelic
test functions are internal: they transcribe
Kottwitz's objects onto the Library's points of `G`, using the factorization
`KottwitzReal.splitCentreEquiv`. `GeometricSide` follows the geometric side of
`Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaStatement`.

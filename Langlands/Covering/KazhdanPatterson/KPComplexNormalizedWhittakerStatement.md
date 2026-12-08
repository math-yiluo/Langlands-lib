# The normalized Whittaker functional over the complex numbers does not vanish

The module `Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerStatement` states the
assertion at the complex places on which Kazhdan and Patterson base the proof of Corollary II.2.4
(§II.2, p. 122). Let `k` be a totally imaginary number field. The corollary concerns the Whittaker
coefficients of the Eisenstein series with the archimedean Whittaker functions removed, multiplied
by `Γ^n_∞(ω) = ∏_{v | ∞} Γ^n_ℂ(ω_v)`. The proof says that "the only statement which remains to be
proved is that the singularities are as described", that "it suffices to consider `σ(ω)` lying in
the closure of the dominant Weyl chamber in `Φ(ℝ)`", and that in this region one has to show that
the functional (when `F = ℂ`)

`f ↦ Γ^n_ℂ(ω)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α) ⟨λ₁, f⟩`

on `V(ω)` is not zero. For this they refer to [44], §2 (F. Shahidi, *Whittaker models for real
groups*, Duke Math. J. 47 (1980), 99–125). The factor `Γ^n_ℂ` is defined on p. 121:

`Γ^n_ℂ(ω₁) = ∏_{α > 0} ∏_{j=1}^{n-1} L_ℂ(ω_{1,α} |·|_ℂ^{j/n})`.

The statement is the proposition `Langlands.KazhdanPatterson.KPComplexNormalizedWhittakerStatement`.
It is not proved here.

## Setting

The module uses the conventions of
`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`, whose page
describes them. Over `ℂ` the cover of Kazhdan and Patterson is `GL_r(ℂ) × μ_n(ℂ)` (p. 101), and
the genuine principal series `V(ω)` is the principal series of `GL_r(ℂ)` tensored with the fixed
faithful character of `μ_n`. A quasicharacter `ω` of the torus is a family of characters
`χᵢ = kpComplexCharacter (k i) (s i)`, `χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}` with `kᵢ ∈ ℤ` and `sᵢ ∈ ℂ`,
and its real exponent `σ(ω)` is `(Re sᵢ)ᵢ`. For the root `α = (i, j)`, `i < j`,
`ω_α(x) = ω(h_α(x)) = χᵢ(x)/χⱼ(x)` (p. 103) has the parameters `(kᵢ - kⱼ, sᵢ - sⱼ)`, and
`ω^n_α = (χᵢ/χⱼ)^n` has the parameters `(n(kᵢ - kⱼ), n(sᵢ - sⱼ))`.

The Jacquet integral `⟨λ₁, f⟩` is `kpComplexCoordinateJacquetIntegral f`, the integral
`∫_N ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n) dn` with `e(z) = exp(2πi(z + z̄))` and the measure `|dz ∧ dz̄|` in
every coordinate. It converges absolutely on the flat families at the dominant parameters
(`Re(sᵢ - sⱼ) > 0` for `i < j`). Kazhdan and Patterson use its meromorphic continuation (p. 105). In
the Library it is represented by any family `Λ` with `IsKPComplexJacquetContinuation k Λ`: `Λ s` is
a linear form for every `s`, and for every flat family `F` the function `s ↦ Λ s (F s)` is
meromorphic on `ℂ^r` (`Langlands.Analysis.Meromorphic.IsMeromorphicOn`, with an open dense domain of
holomorphy `U`) and equals the Jacquet integral at the dominant points of `U`. A flat family `F`
(`IsKPComplexFlatFamily k F`) has `F s` in the principal series of `(k, s)` for every `s`, with a
restriction to `U(r)` that does not depend on `s`.

## The definitions

- `kpComplexMetaplecticGammaFactor n k s` is
  `∏_{i<j} ∏_{j'=1}^{n-1} kpComplexLFactor (kᵢ - kⱼ) (sᵢ - sⱼ + j'/n)`. Since
  `ω_α |·|_ℂ^{j'/n}` has the parameters `(kᵢ - kⱼ, sᵢ - sⱼ + j'/n)`, this is `Γ^n_ℂ(ω)`. For `n = 1`
  it is the empty product `1`.
- `kpComplexMetaplecticLProduct n k s` is `∏_{i<j} kpComplexLFactor (n(kᵢ - kⱼ)) (1 + n(sᵢ - sⱼ))`,
  the product `∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)`.
- `kpComplexNormalizedWhittakerFactor n k s` is the quotient
  `Γ^n_ℂ(ω)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)`.
- `kpComplexClosedDominantRegion r` is the set of `s` with `Re(sᵢ - sⱼ) ≥ 0` for all `i < j`, the
  parameters whose real exponent lies in the closure of the dominant Weyl chamber.

`kpComplexLFactor d a` is the factor `L_ℂ(χ) = (2π)^{1-t} Γ(t)` of p. 101 for
`χ = (z/|z|)^d |z|_ℂ^a`, with `t = a + |d|/2`. It is `π` times the factor `2(2π)^{-t} Γ(t)` of Tate,
*Number theoretic background*, (3.2.1).

## The statement

`KPComplexNormalizedWhittakerStatement` asserts: for every `n ≥ 1`, every `r`, every `k ∈ ℤ^r`,
every `Λ` with `IsKPComplexJacquetContinuation k Λ` and every `s₀` in
`kpComplexClosedDominantRegion r`, there are a flat family `F` for `k` and a complex number `c ≠ 0`
such that, for every set `U` on which `s ↦ Λ s (F s)` is meromorphic in the sense of `IsMeromorphicOn`
(with `U` as domain of holomorphy),

`kpComplexNormalizedWhittakerFactor n k s · Λ s (F s) ⟶ c`  as `s → s₀`, `s ∈ U`.

## Reading of the statement

- **The value at `s₀`.** For an arbitrary vector the Jacquet integral converges absolutely at the
  points of the open dominant region; on its boundary absolute convergence can fail. Vectors
  supported, modulo the Borel subgroup, in a compact subset of the open cell `B w₀⁻¹ N` still give
  absolutely convergent integrals there, since their integrand has compact support in `N`. A
  continuation `Λ` is a representative: the values of `s ↦ Λ s (F s)` off its domain of holomorphy
  are not constrained, so the statement takes the limit through the domain of holomorphy rather than
  the value at `s₀`. A set `U` is open and dense, so the limit is taken along a nontrivial filter. If
  `s ↦ Λ s (F s)` agrees on `U` with a function holomorphic near `s₀`, the limit through `U` is the
  normalized value of that function at `s₀`, and the statement says that this value is `c ≠ 0`.
  This is the source's assertion that the normalized functional does not vanish on `V(ω)` at `s₀`:
  `F s₀` is a vector of `V(ω)` on which it takes the value `c`.
- **The normalization.** For `s₀` in the closed dominant region the normalizing factor is finite and
  nonzero, and continuous at `s₀`. The arguments of `Γ` in `Γ^n_ℂ(ω)` are
  `sᵢ - sⱼ + j'/n + |kᵢ - kⱼ|/2`, of real part at least `1/n > 0`. The arguments of `Γ` in
  `∏_{α>0} L_ℂ(|·|_ℂ ω^n_α)` are `1 + n(sᵢ - sⱼ) + n|kᵢ - kⱼ|/2`, of real part at least `1`. The
  assertion is therefore equivalent to the nonvanishing of the continued Jacquet functional at `s₀`.
  The statement keeps the normalization of the source.
- **Every continuation.** The assertion is made for every continuation `Λ`. Two continuations agree
  on the flat families wherever both are holomorphic, by the identity theorem, since they agree with
  the Jacquet integral on a nonempty open set.
- **The rank.** For `r ≤ 1` the products are empty and the Jacquet integral is `f(1)`.

## Comparison with the source

- Kazhdan–Patterson p. 122 state the assertion inside the proof of Corollary II.2.4, for the
  functional `f ↦ Γ^n_ℂ(ω)⁻¹ ∏_{α>0} L_ℂ(| |_ℂ ω^n_α) ⟨λ₁, f⟩` on `V(ω)` with `σ(ω)` in the closure
  of the dominant Weyl chamber. The module states it for the principal series of `GL_r(ℂ)` for all
  `r` and all `n ≥ 1`, with `λ₁` represented by the continuations of
  `KPComplexJacquetFunctionalEquationStatement`.
- The source gives no proof and refers to Shahidi, *Whittaker models for real groups*, §2.

## The expected proof

1. For `s` near `s₀` the normalizing factor is a continuous nonzero function, by the bound on the
   arguments of `Γ` above.
2. Choose a nonnegative, nonzero smooth function `φ` with compact support in `N`, and let `f₀` be
   the vector of the principal series at `s₀` supported in the open cell `B w₀⁻¹ N` with
   `f₀(w₀⁻¹ n) = e(n) φ(n)`, extended by the equivariance under `B` and by zero outside the cell.
   Let `F` be the flat family through `f₀`. Every `F s` has the same support as `f₀`, a compact set
   modulo `B` inside the open cell, so the Jacquet integrand of `F s` is supported in a fixed
   compact subset of `N`. Hence `J(s) = ∫_N ē(n) F s (w₀⁻¹ n) dn` converges for every `s` and is
   entire in `s`, and `J(s₀) = ∫_N φ(n) dn > 0`.
3. For every domain of holomorphy `U` of `s ↦ Λ s (F s)`, this function equals `J` on `U`. The
   two agree on the nonempty open set of dominant points of the domain given by the continuation
   hypothesis, and the local representations `g • f = h` on connected neighborhoods in
   `IsMeromorphicOn` carry the agreement across the connected space `ℂ^r` by the identity theorem.
4. By step 1 and continuity, the normalized function tends to
   `c = kpComplexNormalizedWhittakerFactor n k s₀ · J(s₀) ≠ 0` through every such `U`.

The source refers instead to Shahidi, §2, for the nonvanishing. A route through compact-finite
vectors is also available in the Library: `Langlands.Global.RankinSelberg.ComplexJacquetUniformContinuation`
constructs entire Jacquet values on compact-finite vectors that agree with the open-cell integral
on the strict chamber, and `Langlands.Global.RankinSelberg.ComplexJacquetNonzero` gives a
compact-finite vector with nonzero value. Using them requires matching their measures and
characters with the conventions of this module.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770). Source
  `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed page − 33.
  - Printed p. 121 (PDF p. 88): `Γ^n_ℂ(ω₁)`.
  - Printed p. 122 (PDF p. 89): Corollary II.2.4 and its proof, with the assertion stated here and
    the reference to [44], §2.
  - Printed p. 105 (PDF p. 72): the continued Jacquet functional `λ = λ_I`, `ω_α`.
  - Printed p. 101 (PDF p. 68): `L` over `ℂ`, `|z|_ℂ = z z̄`, and the splitting of the cover over
    `ℂ`.
- J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and
  L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26. Source
  `tate-1979-number-theoretic-background`: (3.2.1), p. 13 (PDF p. 22).
- Library definitions used: `kpComplexLFactor`, `IsKPComplexFlatFamily` and
  `IsKPComplexJacquetContinuation` (`Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement`),
  and `Langlands.Analysis.Meromorphic.IsMeromorphicOn`.

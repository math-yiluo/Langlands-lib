# Proof of `CyclicInductionSupercuspidalEllipticTestStatement`

Lean module: `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTest`. The module proves

`theorem cyclicInductionSupercuspidalEllipticTest :
  CyclicInductionSupercuspidalEllipticTestStatement.{u, v, uW}`

with the universes `u` of `F`, `v` of `E` and `uW` of the space of `τ` independent. No
ramification hypothesis is made on `E/F`. The proposition is the local input of the simple
trace formula comparison of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 7.7 (printed pp. 167–169). Let `E/F` be a
cyclic extension of degree `d` of nonarchimedean local fields of characteristic zero with
generator `σ₀`, `0 < m`, `κ` a character of `Fˣ` with kernel the norm group, `b` a basis of `E`
over `F`, and `e₀ ≠ 0` with `σ₀ e₀ = (−1)^{m(d−1)} e₀`. For every irreducible supercuspidal
representation `τ` of `GL_m(E)` and all Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)`,
there are Schwartz–Bruhat functions `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` and `a ≠ 0` with

1. `φ` supported in the regular elliptic elements with projectively strongly regular image;
2. `f` supported in the regular elliptic, projectively strongly regular `h` whose image
   `restrictionEmbedding b m h` is regular elliptic and projectively strongly regular;
3. `AreKappaMatching b κ σ₀ e₀ μG μH φ f`;
4. `tr τ(f) = a`, and `tr (τ ∘ σ₀^k)(f) = a` for every `k < d`.

The page of `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement` states the
proposition in detail. The proof does not use the continuity of `κ`.

## Notation

Write `ι = restrictionEmbedding b m`, `s_k = entrywiseAut (σ₀^k) m` for the entrywise action of
`σ₀^k` on `GL_m(E)`, and `V = ellipticTestLocus b m` for the set of `h` with `ι h` regular
elliptic, `tr h ≠ 0` and `tr (ι h) ≠ 0` (module
`Langlands.BaseChange.CyclicInductionEllipticTestSupport`). The set `V` is open, stable under
every `s_k`, meets every neighbourhood of every regular elliptic element of `GL_m(E)`, and each
of its elements satisfies the four conditions of clause 2
(`isOpen_ellipticTestLocus`, `entrywiseAut_mem_ellipticTestLocus`,
`exists_mem_ellipticTestLocus`, `properties_of_mem_ellipticTestLocus`).

## Proof

1. **Character function.** By `characterLocalIntegrability` (module
   `Langlands.BaseChange.EllipticTraceDetermination`) there is a locally integrable `Θ` with
   `tr τ(ψ) = ∫ ψ Θ dμH` for every Schwartz–Bruhat `ψ`, locally constant near every regular
   semisimple element. By `IsCharacterFunction.comp_entrywiseAut`, `Θ ∘ s_k` is a character
   function of `τ ∘ s_k`. Put `S(x) = ∑_{k<d} Θ(s_k x)`.
2. **A regular elliptic point where `S` does not vanish.** By `exists_unitary_realPowerTwist`
   (module `Langlands.BaseChange.SigmaOrbitRealTwist`) there is a real `t` such that the twist
   `τ_t` of `τ` by `χ = |det|_E^t` is irreducible, supercuspidal and unitarizable, with an
   invariant positive definite Hermitian form `B` that is linear in its second variable.
   The character `χ` is invariant under every `s_k`
   (`realPowerCharacter_determinantNorm_entrywiseAut`) and locally constant (its kernel is
   open). The conjugates `ρ_k = τ_t ∘ s_k`, `k < d`, are irreducible
   (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`) and supercuspidal
   (`isSupercuspidal_comp_entrywiseAut`), and `ρ_k` is the twist of `τ ∘ s_k` by `χ`.

   *A windowed coefficient and Schur orthogonality.* Let `z ∈ GL_m(E)` be the scalar given by a
   uniformizer of `F`; then `ord_F N_{E/F}(det z) = md`
   (`determinantNormOrder_baseChange_scalar_uniformizer`, `baseChange_scalar`). The
   representation `ρ_0` is unitarizable and supercuspidal, hence square-integrable
   (`isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal`), with a formal degree `δ₀ > 0`
   for the window measure `normDeterminantWindowMeasure (md) μH`
   (`exists_isCentralFormalDegree`, `normDeterminantWindowMeasure_isHaarMeasure`). Fix `u ≠ 0`
   in the space of `τ` and take the smooth dual functional `ℓ(x) = B(u, x)`. The theorem
   `supercuspidalWindowCoefficientCuspForm` (module
   `Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm`) gives a Schwartz–Bruhat cusp
   form `f` on `GL_m(E)` with `f(g) = w(g) · ℓ(ρ_0(g⁻¹) u)`, where `w = determinantWindow F (md)`
   is the indicator of `0 ≤ ord_F N_{E/F}(det g) < md`. By
   `twistedDistribution_normWindowCoefficient` (module
   `Langlands.BaseChange.NormWindowCoefficientTrace`),
   `tr ρ_0(f) = δ₀⁻¹ · B(u, u) ≠ 0`. If `ρ_k ≅ ρ_0`, then `tr ρ_k(f) = tr ρ_0(f)`
   (`Character.distribution_eq_of_equiv`). Otherwise `ρ_k(f) = 0` by
   `integratedAction_normWindowCoefficient_eq_zero` (module
   `Langlands.BaseChange.NormWindowCoefficientOrthogonality`): the `ρ_k` have a common character
   on the powers of `z` (`exists_zpowers_character_comp_entrywiseAut`, module
   `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction`), so
   `tr ρ_k(f) = 0` (`twistedDistribution_eq_of_integratedAction`). Hence
   `∑_{k<d} tr ρ_k(f) = N · δ₀⁻¹ · B(u, u)`, where `N ≥ 1` is the number of `k` with
   `ρ_k ≅ ρ_0`, and the sum is nonzero.

   *Elliptic trace determination.* The orbital integrals of the cusp form `f` vanish at every
   regular semisimple element that is not regular elliptic (`cuspFormOrbitalVanishing`, module
   `Langlands.BaseChange.CuspFormOrbitalVanishing`). By `ellipticTraceDetermination` (module
   `Langlands.BaseChange.EllipticTraceDetermination`), applied to the combination
   `∑_k tr ρ_k`, this combination cannot vanish on every test function supported in the regular
   elliptic set. So there is a Schwartz–Bruhat `φ₀` supported in the regular elliptic set with
   `∑_k tr ρ_k(φ₀) ≠ 0`. By `Character.distribution_twist_weightedTest`,
   `tr ρ_k(φ₀) = tr (τ ∘ s_k)(χ φ₀) = ∫ χ φ₀ · (Θ ∘ s_k) dμH`, so `∫ χ φ₀ · S dμH ≠ 0`. As
   `φ₀` vanishes off the regular elliptic set, there is a regular elliptic `t₀` with
   `S(t₀) ≠ 0`.

   *A point of `V`.* Each `s_k t₀` is regular semisimple, since its characteristic polynomial is
   the image of that of `t₀` under `σ₀^k` (`charpoly_entrywiseAut`) and separability is
   preserved. So each `Θ ∘ s_k`, hence `S`, is constant near `t₀`, and
   `exists_mem_ellipticTestLocus` gives `δ ∈ V` with `S(δ) = S(t₀) ≠ 0`.
3. **Localized matching tests.** Let `U ⊆ GL_{md}(F)` be the open set of regular elliptic
   elements with nonzero trace; it contains `ι δ`. For `i < d` let `U' i` be the interior of the
   set of `x ∈ V` with `Θ(s_k x) = Θ(s_k (s_i δ))` for all `k < d`. It contains `s_i δ`, since
   `s_i δ ∈ V`, `V` is open and each `Θ ∘ s_k` is locally constant near the regular semisimple
   element `s_i δ`. The theorem `exists_localizedKappaMatchingTests` (module
   `Langlands.BaseChange.CyclicInductionLocalizedTests`) gives `φ` supported in `U`, functions
   `f_i` supported in `U' i`, and `a₀ ≠ 0` with `AreKappaMatching b κ σ₀ e₀ μG μH φ (∑_i f_i)`
   and `(∫ f_i dμH) · Δ(δ)* = a₀` for every `i`, where `Δ` is `inductionTransferFactor`. Hence
   `Δ(δ)* ≠ 0` and all `∫ f_i dμH` equal one number `c ≠ 0`. Put `f = ∑_i f_i`.
4. **Traces.** On the support of `f_i`, `Θ ∘ s_k` is the constant `Θ(s_k s_i δ)`. So for `k < d`,
   `tr (τ ∘ s_k)(f) = ∑_i ∫ f_i · (Θ ∘ s_k) dμH = c ∑_{i<d} Θ(s_k s_i δ)`. Now
   `s_k s_i = s_{(k+i) mod d}`, since `σ₀` has order `d` (`entrywiseAut_mul_apply`,
   `pow_mod_orderOf`), and `i ↦ k + i` is a bijection of `Fin d`, so the sum is `S(δ)`. With
   `a = c · S(δ) ≠ 0` this gives clause 4; the case `k = 0`, where `Θ ∘ s_0 = Θ`, gives
   `tr τ(f) = a`.
5. **Supports.** Clause 1 holds since every element of `U` is regular elliptic with nonzero
   trace, hence projectively strongly regular
   (`isProjectivelyStronglyRegular_of_trace_ne_zero`). Clause 2 holds since `f h ≠ 0` forces
   `f_i h ≠ 0` for some `i`, so `h ∈ U' i ⊆ V`.

## Comparison with the source and with the statement page

In Henniart–Herb (7.7, printed pp. 167–169) the local function on `GL_{md}(F)` at the special
place is supported on the regular elliptic elements with strongly regular image in `PGL_{md}`,
and its partner on `GL_m(E)` comes from Theorem 3.8 (printed p. 142; "the same technique
shows", printed pp. 168–169). The sketch on the statement page builds a `σ₀`-invariant `f` on
`GL_m(E)`, proves its transfer compatibility, and cuts down the partner given by the theorem
`cyclicInductionRegularTransfer` (Theorem 3.8 (ii)). The Lean proof instead obtains `φ` and `f`
together from `exists_localizedKappaMatchingTests`, whose `f` is a sum of pieces localized near
the Galois conjugates `s_i δ`. That `f` need not be `σ₀`-invariant: the equality of the traces
of the conjugates comes from the constancy of every `Θ ∘ s_k` on each piece and the equality of
the integrals of the pieces.

The point `δ` is found as in step 2 of the sketch: Schur orthogonality for a windowed
coefficient of a unitary twist of `τ` makes the sum of the traces of the twisted conjugates
nonzero, and the orbital integrals of that coefficient vanish off the elliptic set. The sketch
then writes the sum as an integral over the regular elliptic set by the Weyl integration
formula; the Lean proof uses instead elliptic trace determination
(`ellipticTraceDetermination`) to pass to a test function supported in the regular elliptic
set. The twist is by a real power of `|det|_E`, which makes the twist unitarizable
(`exists_unitary_realPowerTwist`), and the window is the determinant window of length `md`
rather than an average over `E^×/F^×`. Every result the proof uses is local: no global trace
formula enters the proof.

## Modules

* `Langlands.BaseChange.CyclicInductionEllipticTestSupport`: the set `ellipticTestLocus`, its
  properties, and character functions of Galois conjugates.
* `Langlands.BaseChange.CyclicInductionLocalizedTests`: matching tests localized near an
  elliptic element and its Galois conjugates.
* `Langlands.BaseChange.SigmaOrbitRealTwist`: a supercuspidal representation becomes
  unitarizable after a real power twist.
* `Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm`: windowed matrix coefficients
  of a supercuspidal representation as Schwartz–Bruhat cusp forms.
* `Langlands.BaseChange.NormWindowCoefficientTrace` and
  `Langlands.BaseChange.NormWindowCoefficientOrthogonality`: Schur orthogonality for windowed
  coefficients.
* `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction`: a common
  character of the Galois conjugates on the powers of a central scalar.
* `Langlands.BaseChange.CuspFormOrbitalVanishing`: orbital integrals of cusp forms vanish off
  the elliptic set.
* `Langlands.BaseChange.EllipticTraceDetermination`: local integrability of characters and
  elliptic trace determination.
* `Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction`: invariance of real
  power characters of `|det|` under the Galois action.

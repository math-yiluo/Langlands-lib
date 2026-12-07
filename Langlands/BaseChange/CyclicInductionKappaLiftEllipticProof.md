# Proof of `CyclicInductionKappaLiftEllipticStatement`

Lean module: `Langlands.BaseChange.CyclicInductionKappaLiftEllipticProof`. The module proves

`theorem cyclicInductionKappaLiftElliptic :
  CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW}`

with the universes `u` of `F`, `v` of `E`, `uV` of the space of `π` and `uW` of the space of `τ`
independent. This is the first sentence of the proof of Corollary 2 in Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke Math. J. 78 (1995),
5.3 (printed p. 152): the `κ`-lift `π` of an irreducible square-integrable representation `τ`
is `κ`-elliptic. In the setting of `CyclicInductionDiscreteSeriesTemperedStatement`, if
`IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c` holds, then for every Haar measure `μG` on
`GL_{md}(F)` some Schwartz–Bruhat function `φ` with `IsEllipticSupported φ` has
`twistedDistribution μG π hπ A φ ≠ 0`. The page of
`Langlands.BaseChange.CyclicInductionKappaLiftEllipticStatement` states the proposition in detail.

Henniart–Herb derive the corollary from the character formula (3.11) and the linear independence
of the characters of essentially square-integrable representations on the elliptic set
(Proposition 5.2). The Lean proof uses the distribution form of the character identity, which is
part of `IsKappaLift`, and a nonvanishing result for sums of characters of square-integrable
representations on the elliptic set
(`exists_ellipticSupported_sum_distribution_ne_zero`, module
`Langlands.BaseChange.DiscreteSeriesEllipticTraceSum`). The construction of the test functions
follows the proof of `cyclicInductionSupercuspidalEllipticTest` (module
`Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTest`, Henniart–Herb 7.7). Only the
first step differs: for a supercuspidal `τ` that proof uses Schur orthogonality for a matrix
coefficient, while here the nonvanishing of the sum of characters on the elliptic set is quoted.
Neither the irreducibility of `π` nor the continuity of `κ` is used.

## Proof

Write `ι = restrictionEmbedding b m` and `s k` for the entrywise action of `σ₀^k` on `GL_m(E)`.
Fix a Haar measure `μH` on `GL_m(E)`.

1. **Character functions.** `characterLocalIntegrability` gives a character function `Θ` of `τ`,
   locally integrable and locally constant near each regular semisimple element. By
   `IsCharacterFunction.comp_entrywiseAut`, `x ↦ Θ(s k x)` is a character function of the
   conjugate `τ ∘ s k`. Let `S(x) = ∑_{k < d} Θ(s k x)`.
2. **A regular elliptic point with `S ≠ 0`.** The conjugates `ρ k = τ ∘ s k`, `k < d`, are
   irreducible (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`) and square-integrable
   (`isSquareIntegrableModCenter_comp_continuousMulEquiv`, for every Haar measure on the central
   quotient). By `exists_ellipticSupported_sum_distribution_ne_zero`, some `φ₀` supported in the
   regular elliptic set of `GL_m(E)` has `∑_k tr ρ k (φ₀) ≠ 0`. This sum equals
   `∫ φ₀(x) S(x) dμH(x)`. If `S` vanished at every regular elliptic element, the integrand would
   vanish everywhere. So `S(t₀) ≠ 0` for some regular elliptic `t₀`.
3. **A point of `ellipticTestLocus b m`.** The conjugates `s k t₀` are regular semisimple
   (`charpoly_entrywiseAut`), so `S` is constant near `t₀`. By `exists_mem_ellipticTestLocus`
   there is `δ ∈ ellipticTestLocus b m` with `S(δ) = S(t₀) ≠ 0`. In particular `ι δ` is regular
   elliptic in `GL_{md}(F)`. The locus is open (`isOpen_ellipticTestLocus`) and stable under
   every `s k` (`entrywiseAut_mem_ellipticTestLocus`). Its elements are regular elliptic in
   `GL_m(E)` (`properties_of_mem_ellipticTestLocus`).
4. **Localized matching tests.** Let `U` be the regular elliptic set of `GL_{md}(F)`, which is
   open (`isOpen_regularElliptic`). For `i < d` let `U' i` be the interior of the set of points
   `x` of the locus with `Θ(s k x) = Θ(s k (s i δ))` for all `k < d`. It is an open neighbourhood
   of `s i δ`, by step 3 and the local constancy of `Θ` at the regular semisimple points
   `s k (s i δ)`. Applied to `δ`, `U` and the `U' i`, `exists_localizedKappaMatchingTests` gives
   `φ` supported in `U` and in the regular semisimple set, functions `f i` supported in `U' i`
   with `f = ∑_i f i` supported where `ι` is regular semisimple, and a number `a ≠ 0`. These
   satisfy `AreKappaMatching b κ σ₀ e₀ μG μH φ f` and
   `(∫ f i dμH) · Δ(δ)* = a` for every `i`, where `Δ` is `inductionTransferFactor b κ σ₀ e₀`.
   Hence `Δ(δ)* ≠ 0`, and all the integrals `∫ f i dμH` are one number `c₀ ≠ 0`.
5. **The trace of `τ` on `f`.** On the support of `f i`, `Θ` is constant with value
   `Θ(s i δ)` (the case `k = 0` of the definition of `U' i`). So
   `tr τ(f) = ∫ f(x) Θ(x) dμH(x) = ∑_i c₀ Θ(s i δ) = c₀ S(δ) ≠ 0`.
6. **The character identity.** The function `φ` is supported in the regular elliptic set, so
   `IsEllipticSupported φ` holds. The identity in `IsKappaLift`, applied to `μG`, `μH`, `φ` and
   `f`, gives `twistedDistribution μG π hπ A φ = c · tr τ(f) = c · c₀ · S(δ)`. This is nonzero
   because `c ≠ 0`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). Proposition 3.11, printed pp. 144–146; Proposition 5.2, printed p. 151;
  5.3, Corollary 2 and its proof, printed p. 152; 7.7, printed pp. 167–169.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)

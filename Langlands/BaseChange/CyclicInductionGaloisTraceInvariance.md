# Proof of `CyclicInductionGaloisTraceInvarianceStatement`

Lean module: `Langlands.BaseChange.CyclicInductionGaloisTraceInvariance`. The module proves

`theorem cyclicInductionGaloisTraceInvariance :
  CyclicInductionGaloisTraceInvarianceStatement.{u, v, uW}`

with the universes `u` of `F`, `v` of `E` and `uW` of the space of `τ` independent. The page of
`Langlands.BaseChange.CyclicInductionGaloisTraceInvarianceStatement` states the proposition in
detail. In short: let `F` be a nonarchimedean local field of characteristic zero, `E/F` cyclic of
degree `d` with generator `σ₀`, `κ` a character of `Fˣ` with kernel the norm subgroup, `b` a
basis of `E` over `F` and `e₀ ∈ E`. If a Schwartz–Bruhat function `f` on `GL_m(E)` is supported
in the elements `h` with `restrictionEmbedding b m h` regular semisimple in `GL_{md}(F)`, and
`AreKappaMatching b κ σ₀ e₀ μG μH φ f` holds for Haar measures `μG`, `μH` and a function `φ` on
`GL_{md}(F)`, then for every irreducible admissible `τ` of `GL_m(E)` and every `j`,

`Character.distribution μH (τ ∘ GL_m(σ₀^j)) f = Character.distribution μH τ f`.

The proof does not use the continuity of `κ`, the hypothesis `0 < m`, `e₀ ≠ 0`, or the
normalization `σ₀ e₀ = (−1)^{m(d−1)} e₀`. The transformation rule of the transfer factor under
Galois conjugation (`inductionTransferFactor_entrywiseAut_pow`) has no hypothesis on `e₀`; the
factor `inductionTransferFactorTwo` is defined to be `0` when `e₀` times the resultant product is
not in the image of `Fˣ`.

Throughout, `R = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`, and for `τ' ∈ Gal(E/F)` the
entrywise action of `τ'` on `GL_m(E)` as a topological group automorphism is
`TwistedVanDijk.entrywiseContinuousAut τ' m`. It preserves every Haar measure of `GL_m(E)`
(`TwistedVanDijk.map_entrywiseAut_eq`).

## Step 1: traces are determined by regular orbital integrals

`distribution_eq_of_regularOrbitalIntegral_eq`. Let `K` be a nonarchimedean local field of
characteristic zero, `μ` a Haar measure on `GL_n(K)` and `ρ` an irreducible admissible
representation of `GL_n(K)`. If two Schwartz–Bruhat functions `f₁`, `f₂` satisfy
`orbitalIntegral γ ν f₁ = orbitalIntegral γ ν f₂` for every regular semisimple `γ`, every right
invariant Haar measure `μγ` on the centralizer of `γ` and every quotient measure `ν` compatible
with `μ` and `μγ` (`IsCompatible`), then `ρ` has the same trace at `f₁` and `f₂`.

Proof in Lean:

1. `characterLocalIntegrability` (module `Langlands.BaseChange.EllipticTraceDetermination`)
   gives a function `Θ` that is locally integrable for every Haar measure and represents the
   trace, `tr ρ(f) = ∫ f Θ dμ` (`IsCharacterFunction`), and that is constant near each regular
   semisimple element. So `Θ(t)` is the character value of `ρ` at a regular semisimple `t`
   (`HasCharacterValue`). Character values are unique (`HasCharacterValue.unique`) and invariant
   under conjugation (`HasCharacterValue.conjugate`), which gives `Θ(x⁻¹ t x) = Θ(t)` for
   regular semisimple `t`.
2. The regular semisimple set is open and conull (`regularSemisimpleOpenConull`), so
   `∫ f Θ dμ` is the integral over that set.
3. Choose a set `S` of representatives of the conjugacy classes of Weyl tori
   (`WeylTorus.exists_isRepresentativeSet`) and, for each `T`, a Haar measure on `T` and a
   compatible quotient measure on `T \ GL_n(K)` (`WeylTorus.exists_ordinaryMeasures`). The
   ordinary Weyl integration formula (`ordinaryWeylHaarLocalPushforwards`,
   `ordinaryWeylIntegralDecomposition`) writes `∫ f Θ dμ` over the regular set as
   `∑_{T ∈ S} |W_T(K)|⁻¹ ∫_{T_reg} w_T(t) ∫_{T \ GL_n(K)} f(x⁻¹ t x) Θ(x⁻¹ t x) dν_T(x) dμ_T(t)`,
   where `W_T(K) = N_{GL_n(K)}(T) / T` is the rational Weyl group of the group `T` of rational
   points (`WeylTorus.RationalWeylGroup`) and `w_T = T.discriminantWeight` is the normalized
   absolute value `|D(t)|_K` of the Weyl discriminant. In Lean the summand is the integral of
   `WeylTorus.ordinaryOrbitIntegrand`, which carries the factor `|W_T(K)|⁻¹`.
4. By step 1 the inner integral is `Θ(t) ∫ f(x⁻¹ t x) dν_T(x)`, and
   `WeylTorus.exists_orbitalIntegral_eq` identifies the last integral with
   `orbitalIntegral t νt f` for a compatible pair `(μt, νt)` on the centralizer of `t`. The
   hypothesis for `t` gives equal integrands for `f₁` and `f₂`, hence equal traces.

## Step 2: `κ`-orbital integrals at conjugate elements

`kappaOrbitalIntegral_conj_of_compatible`. Let `K` be a topological field such that `GL_n(K)`
is Hausdorff and locally compact, give `GL_n(K)` its Borel σ-algebra, and let `μ` be a left
invariant measure on `GL_n(K)`. Let `g' = y⁻¹ g y` in `GL_n(K)`, let `κ ∘ det` be trivial on the
centralizer of `g`, and let `μT`, `μT'` be right invariant measures on the centralizers of `g`
and `g'`, with `μT'` finite on compact sets and positive on nonempty open sets, and with `μT'`
(read in `GL_n(K)`) the image of `μT` under `t ↦ y⁻¹ t y`. For quotient measures `ν`, `ν'`
compatible with `μ / μT` and `μ / μT'`,

`kappaOrbitalIntegral κ g' ν' φ = κ(det y)⁻¹ · kappaOrbitalIntegral κ g ν φ`.

The centralizer measure `μT'` is the image of `μT` under the conjugation isomorphism of
centralizers (`twistedCentralizerConj`), so `ν'` is the image of `ν` under the induced map of
quotients: that image is compatible with `μ` and `μT'` (`isCompatible_map_twistedConj`, which
uses the left invariance of `μ`), and a quotient measure compatible with `μ` and a right
invariant `μT'` that is finite on compact sets and positive on nonempty open sets is unique
(`IsCompatible.unique`). `κ ∘ det` is also trivial on the centralizer of `g'`. Substituting
`x ↦ y⁻¹ x` in `∫ κ(det x) φ(x⁻¹ g' x) dν'(x)` gives the factor `κ(det y)⁻¹`.

Without the conditions on `μT'` the identity can fail: when `μ = μT = μT' = 0` and
`g = g' = y = 1` in `GL_1`, the quotient is a point and every nonzero finite measure on it is
compatible.

## Step 3: measures on the centralizer in `GL_{md}(F)`

`exists_restrictionCentralizer_measures`. Let `μG` be a Haar measure on `GL_{md}(F)`. If `R δ`
is regular semisimple and `μT` is a right invariant Haar measure on the centralizer of `δ` in
`GL_m(E)`, then the image of `μT` under the isomorphism of centralizers
`restrictionCentralizerEquiv` is a right invariant Haar measure `μTG` on the centralizer of `R δ`
in `GL_{md}(F)`. Both have the same image in `GL_{md}(F)`, and
`compatibleMeasureExists` gives a quotient measure compatible with `μG` and `μTG`. These are the
measures for which `KappaMatchAt` compares the two sides.

## Step 4: Galois invariance of the orbital integrals of `f`

`orbitalIntegral_entrywiseAut_eq_of_areKappaMatching`. This is Henniart–Herb, §4.4, Remark 2.
Let `F` be infinite, `σ₀` a generator of `E/F` of order `d` (`IsCyclicAlgebra σ₀ d`), `κ` a
character of `Fˣ` with kernel the norm subgroup, and `μG`, `μH` Haar measures on `GL_{md}(F)`
and `GL_m(E)`. Let `f : GL_m(E) → ℂ` vanish outside the elements `h` with `R h` regular
semisimple, and let `AreKappaMatching b κ σ₀ e₀ μG μH φ f` hold. Let `α` be the entrywise action
of `σ₀^e`, `γ ∈ GL_m(E)`, `μT` a right invariant Haar measure on the centralizer of `γ` and `ν` a
quotient measure compatible with `μH` and `μT`. Then

`orbitalIntegral (α γ) (ν transported along α) f = orbitalIntegral γ ν f`.

Write `S = restrictionGaloisUnit b (σ₀^e) m`, so that `R(α h) = S R(h) S⁻¹` for all `h`
(`restrictionEmbedding_entrywiseAut`).

* If `R γ` is not regular semisimple, neither is `R(α γ)` (`isRegularSemisimple_conj_iff`). The
  support hypothesis on `f` then makes the orbit function of `f` vanish identically at both
  elements, so both orbital integrals are `0`.
* If `R γ` is regular semisimple, so is `R(α γ)`. Step 3 gives `G`-side measures at `γ`, and
  `AreKappaMatching` gives
  `orbitalIntegral γ ν f = Δ(γ) · Λ_κ(φ, R γ)` with `Δ = inductionTransferFactor b κ σ₀ e₀`.
  At `α γ`, the centralizer measure is the image of `μT` under `glCentralizerMap`, compatible
  with the transported quotient measure (`isCompatible_glCentralizerMap`, using that `α`
  preserves `μH`). Step 3 and the matching hypothesis give
  `orbitalIntegral (α γ) ν' f = Δ(α γ) · Λ_κ(φ, R(α γ))`. The two `G`-side centralizer measures
  are related by conjugation by `S`, so Step 2 with `y = S⁻¹` applies; `κ ∘ det` is trivial on
  the centralizer of `R γ` by `kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`. This
  gives `Λ_κ(φ, R(α γ)) = κ(det S) · Λ_κ(φ, R γ)`.
* With `ε = (−1)^{m(d−1)}` (`inductionSign`), `det S = ε^e` (`restrictionGaloisUnit_pow`,
  `determinant_restrictionGaloisUnit`) and `Δ(α γ) = κ(ε)^e Δ(γ)`
  (`inductionTransferFactor_entrywiseAut_pow`). Since `κ(ε)² = κ(ε²) = 1`,
  `Δ(α γ) Λ_κ(φ, R(α γ)) = κ(ε)^{2e} Δ(γ) Λ_κ(φ, R γ) = Δ(γ) Λ_κ(φ, R γ)`.

## Step 5: the theorem

Let `α` be the entrywise action of `σ₀^j`. It preserves `μH`, so
`Character.distribution_comp_automorphism` gives
`tr (τ ∘ α)(f) = tr τ(f ∘ α⁻¹)`. Since `σ₀^d = 1`, `α⁻¹` is the entrywise action `α'` of
`σ₀^{j(d−1)}`. By Step 1 for `K = E`, `n = m` and `ρ = τ`, it suffices that `f ∘ α'` and `f` have
the same orbital integrals at every regular semisimple `γ` of `GL_m(E)` and every compatible pair
of measures. `orbitalIntegral_glOrbitQuotientMap` rewrites the orbital integral of `f ∘ α'` at
`γ` as the orbital integral of `f` at `α' γ` for the transported quotient measure, and Step 4
with `e = j(d−1)` identifies it with the orbital integral of `f` at `γ`.

## Comparison with the source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), 131–192, §4.3 (Lemma and Corollary, printed p. 148) and §4.4, Remark 2
(printed p. 149). Henniart–Herb compute `Δ(σγ)` and `det n_σ` (Lemma 4.3), deduce that
`Δ(x⁻¹ γ x) = κ(det x) Δ(γ)` for `x` in the normalizer of `H = GL_m(E)` in `GL_{md}(F)`
(Corollary), and conclude in Remark 2 that the orbital integrals of a matching `f` are invariant
under `Gal(E/F)`. Step 4 follows this argument; the Lean proof works directly with the
Galois-conjugate element `α γ` and the matrix `S`, rather than with a general element of the
normalizer. Henniart–Herb then use the corresponding identity of traces without further proof
(top of printed p. 178). Steps 1 and 5 supply it: the trace is an integral of the character over
the regular set, and the Weyl integration formula reduces it to regular orbital integrals.

## Modules used

* `Langlands.BaseChange.EllipticTraceDetermination`: local integrability of characters
  (`characterLocalIntegrability`); `Langlands.BaseChange.CharacterFunction`,
  `Langlands.JacquetLanglands.LocalCharacter` and
  `Langlands.BaseChange.CharacterLocalValueConjugation`: character functions and character
  values.
* `Langlands.BaseChange.RegularSetOpenConull`: the regular semisimple set is open and conull.
* `Langlands.BaseChange.OrdinaryWeylIntegralDecomposition`,
  `Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards`,
  `Langlands.BaseChange.ConcordantIntegralComparison`: the ordinary Weyl integration formula over
  representatives of Weyl tori and orbital integrals at points of a torus.
* `Langlands.BaseChange.CyclicInductionTransfer`: `inductionTransferFactor`,
  `kappaOrbitalIntegral`, `AreKappaMatching`.
* `Langlands.BaseChange.CyclicInductionGaloisConjugacy`: the matrix `restrictionGaloisUnit`, its
  determinant, and the transfer factor under Galois conjugation.
* `Langlands.BaseChange.CyclicInductionGaloisCompatibility`: transport of centralizer and
  quotient measures and of orbital integrals along automorphisms of `GL_n`.
* `Langlands.BaseChange.CyclicInductionRestriction` and
  `Langlands.BaseChange.CyclicInductionCentralizer`: the isomorphism of centralizers under the
  restriction embedding and the triviality of `κ ∘ det` on centralizers.
* `Langlands.BaseChange.TwistedOrbitalConjugation`,
  `Langlands.Analysis.Local.QuotientCompatibleScaling` and
  `Langlands.Analysis.Local.QuotientMeasureExistence`: compatible quotient measures under
  conjugation, their uniqueness, and their existence for closed subgroups.
* `Langlands.Representation.Character.TransportProof`: traces under automorphisms of the group.

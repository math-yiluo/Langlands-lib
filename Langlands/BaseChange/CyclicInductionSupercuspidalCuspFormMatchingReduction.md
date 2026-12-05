# Matching cusp forms for cyclic automorphic induction from the `κ`-lift

The module `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction` proves
that the existence of matching cusp forms for a supercuspidal representation with trivial
Galois stabilizer follows from two results of Henniart–Herb: the existence of `κ`-lifts of
discrete series (Theorem 8.1 (A)(i)) and the supercuspidality of the `κ`-lift of such a
supercuspidal representation (Proposition 5.5, case `d₁ = 1`).

## Statement

`CyclicInductionSupercuspidalCuspFormMatchingFromLiftStatement.{u, v, uV, uW}` is the
implication

```
CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} →
  CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW}
```

The universes are those of the base field `F` (`u`), the extension field `E` (`v`), the space
of the lift (`uV`) and the space of the supercuspidal representation (`uW`). The theorem
`cyclicInductionSupercuspidalCuspFormMatchingFromLift` proves the implication at all four
universe parameters; it is `cyclicInductionSupercuspidalCuspFormMatching_of_lift`. Only the
axioms `propext`, `Classical.choice` and `Quot.sound` are used.

The three propositions:

- `CyclicInductionDiscreteSeriesLiftStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement`): every irreducible
  square-integrable representation `τ` of `GL_m(E)` has an irreducible admissible, unitarizable
  and generic `κ`-lift `π` on `GL_{md}(F)`, with an intertwiner `A` and a constant `c`
  (`IsKappaLift b κ σ₀ e₀ τ _ π _ A c`).
- `CyclicInductionKappaLiftSupercuspidalStatement` (module
  `Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalStatement`): every irreducible
  admissible `κ`-lift of an irreducible supercuspidal `τ` isomorphic to none of its conjugates
  `τ ∘ σ₀^k`, `0 < k < d`, is supercuspidal.
- `CyclicInductionSupercuspidalCuspFormMatchingStatement` (module
  `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement`): for such a
  `τ` and all Haar measures `μG` on `G = GL_{md}(F)` and `μH` on `H = GL_m(E)` there are cusp
  forms `φ` on `G` and `f` on `H` (Schwartz–Bruhat functions with vanishing constant terms)
  with `AreKappaMatching b κ σ₀ e₀ μG μH φ f`, and a number `a ≠ 0` with `tr τ(f) = a` and
  `tr (τ ∘ σ₀^k)(f) = a` for all `k < d`.

## Notation

`F` is a nonarchimedean local field of characteristic zero, `E/F` cyclic of degree `d` with
generator `σ₀` (`IsCyclicAlgebra σ₀ d`), `κ` a continuous character of `F^×` with kernel the
norm group `N_{E/F}(E^×)`, `b` an `F`-basis of `E`, and `ι = restrictionEmbedding b m : H → G`.
`Δ(γ) = inductionTransferFactor b κ σ₀ e₀ γ` is the transfer factor. For `γ ∈ H` with `ι(γ)`
regular semisimple, `Λ^G_κ(φ, ι(γ)) = kappaOrbitalIntegral κ (ι γ) ν_G φ` and
`Λ^H(f, γ) = orbitalIntegral γ ν_H f`, and matching means `Δ(γ) Λ^G_κ(φ, ι γ) = Λ^H(f, γ)`.

The window `w = determinantWindow F (md)` is the indicator of
`0 ≤ ord_F N(det x) < md`, on `G` (with the trivial norm) and on `H` (with `N = N_{E/F}`). It
depends only on `det x`, so it is invariant under conjugation, and
`w(ι(h)) = w(h)` (`determinantWindow_restrictionEmbedding`). Let `ϖ` be a uniformizer of `F`;
the scalar `ϖ` has norm determinant order `md` both in `G` and, through `F ⊂ E`, in `H`
(`determinantNormOrder_scalar_uniformizer`, `determinantNormOrder_baseChange_scalar_uniformizer`).
`normDeterminantWindowMeasure (md) μ` is the image in the central quotient of `μ` restricted
to the window; it is a Haar measure there (`normDeterminantWindowMeasure_isHaarMeasure`).
Formal degrees `IsCentralFormalDegree` are taken relative to these window measures.

An `InvariantPositiveForm` is an invariant inner product `B`, linear in the second variable;
`B.toSmoothDual v` is the functional `x ↦ B(v, x)`.

## Proof

### General lemmas (section `Generic`)

Let `π` be an irreducible supercuspidal representation of `GL_n(F)`, `0 < n`, with an invariant
inner product `B`, `A` an intertwiner with `π(g) A = κ(det g) A π(g)`, `ψ` a function on `F^×`,
and `γ` regular elliptic with `κ(det t) = 1` on its centralizer `T`. Consider the windowed,
`ψ ∘ det`-weighted inverse coefficient
`φ(x) = w(x) ψ(det x) α B(A u, π(x⁻¹) u)`.

- `determinant_conj`: `det(x⁻¹ γ x) = det γ`.
- `kappaOrbitalIntegral_windowCoefficient`: there is a twisted character value `Θ` of `(π, A)`
  at `γ` with
  `vol_w(T) · Λ_κ(φ, γ) = ψ(det γ) w(γ) · conj(δ⁻¹ ᾱ B(u, u) Θ)`,
  where `vol_w(T)` is the integral of the window over `T` and `δ` is the formal degree of `π`
  for the window measure. By invariance and Hermitian symmetry of `B`,
  `φ(x⁻¹ γ x) = ψ(det γ) w(x⁻¹ γ x) conj ℓ(π(x⁻¹ γ x)(A u))` with `ℓ = ᾱ B(u, ·)`
  (`InvariantPositiveForm.toSmoothDual_smul_inv_apply`, `determinant_conj`), so the formula is
  `kappaWindowedCoefficientOrbital` (module `Langlands.BaseChange.KappaWindowedCoefficientOrbital`)
  multiplied by `ψ(det γ)` (`kappaOrbitalIntegral_congr_conj_mul`).
- `hasCompactSupport_windowCoefficient_orbit`: the windowed orbit `x ↦ w(x) φ(x⁻¹ γ x)` has
  compact support, by the same rewriting and
  `hasCompactSupport_determinantWindow_conjCoefficient_orbit`.
- `integral_determinantWindow_glCentralizer_ne_zero`: `vol_w(T) ≠ 0` for every Haar measure on
  `T`. The library lemma `integral_determinantWindow_subgroup_ne_zero` reduces this to a
  compactly supported function `g` on the group that is nonzero wherever the window is nonzero
  on `T`. Take `g(y) = w(y) conj B(u, π(y⁻¹ γ y) π(γ⁻¹) u)` for a vector `u ≠ 0`: on `T` it is
  `w(t) B(u, u)`, and `B(u, u) ≠ 0`.

### Traces (section `Traces`)

`distribution_sum_normWindowCoefficient`: let `P_i` (`i` in a finite type) be pairwise
inequivalent irreducible supercuspidal representations of `GL_n(F)` on one space, acting by a
common character `χ` on the powers of a scalar `z` whose norm determinant order is the window
length `k`, with formal degrees `δ_i` for the window measure. If
`f_i(g) = w(g) ℓ_i(P_i(g⁻¹) u_i)`, then `tr P_j(∑_i f_i) = δ_j⁻¹ ℓ_j(u_j)` for every `j`. The
term `i = j` is `twistedDistribution_normWindowCoefficient` with the identity operator; for
`i ≠ j`, `integratedAction_normWindowCoefficient_eq_zero` (Schur orthogonality, module
`Langlands.BaseChange.NormWindowCoefficientOrthogonality`) shows that `P_j(f_i) = 0`.

### Unitary lifts (section `Core`)

`exists_zpowers_character_comp_entrywiseAut`: a representation `τ` of `GL_m(E)` with a unitary
central character and all its conjugates `τ ∘ σ^i` act by one character on the powers of a
scalar with entries in `F`, since `σ` fixes such scalars (`entrywiseAut_scalar_algebraMap`).

`cyclicInductionCuspFormMatching_of_unitaryLift`: let `τ` be an irreducible supercuspidal
representation of `H` with an invariant inner product `B_τ`, isomorphic to none of its
conjugates `τ ∘ σ₀^k`, `0 < k < d`, and let `π` be an irreducible supercuspidal representation
of `G` with an invariant inner product `B_π` and `IsKappaLift b κ σ₀ e₀ τ _ π _ A c`. Let
`ψ_F`, `ψ_E` be locally constant functions on `F^×`, `E^×` with
`ψ_F(det ι(γ)) = ψ_E(det γ)`. Then for all Haar measures there are cusp forms `φ` on `G` and
`f` on `H` (Schwartz–Bruhat functions with vanishing constant terms), an auxiliary
Schwartz–Bruhat trace test `f₀` on `H`, and a complex number `a ≠ 0` with
`f = (ψ_E ∘ det) f₀`, `AreKappaMatching b κ σ₀ e₀ μG μH φ f`, and `tr (τ ∘ σ₀^k)(f₀) = a`
for all `k < d`. The conclusion does not record vanishing constant terms for `f₀`; the
summands chosen for it in step 2 have them, but only `φ` and `f` are used as cusp forms.
The proof (in which `a = c̄`):

1. *Data.* `c ≠ 0` and `A` is a `κ`-intertwiner (`IsKappaLift`); `κ` is locally constant
   (`locallyConstant_cyclicInductionCharacter`). Choose nonzero vectors `u_G` of `π` and `u_H`
   of `τ` (irreducible representations are nonzero). Put `P_i = τ ∘ σ₀^i` for `i < d`, with the
   pulled-back inner product `B_i` (`invariantPositiveFormComp`); they are irreducible,
   supercuspidal (`isSupercuspidal_comp_entrywiseAut`) and pairwise inequivalent
   (`conjugates_pairwise_isEmpty_equiv`). `τ` is square-integrable modulo the centre
   (`isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal`), hence has a unitary central
   character, and `exists_zpowers_character_comp_entrywiseAut` gives the common character of
   the `P_i` on the powers of the scalar `ϖ`. Let `d_G` be the formal degree of `π` and `δ_i`
   that of `P_i`, for the window measures of `μG` and `μH`
   (`exists_isCentralFormalDegree`).
2. *The functions.* Put `α = d_G / B_π(u_G, u_G)` and `β_i = c̄ δ_i / B_τ(u_H, u_H)`, and
   `φ(x) = w(x) ψ_F(det x) α B_π(A u_G, π(x⁻¹) u_G)`,
   `f'_i(x) = w(x) ψ_E(det x) β_i B_i(u_H, P_i(x⁻¹) u_H)`,
   `f₀_i(x) = w(x) β_i B_i(u_H, P_i(x⁻¹) u_H)`.
   These are Schwartz–Bruhat functions with vanishing constant terms by
   `supercuspidalWindowCoefficientCuspForm`. Put `f = ∑_i f'_i`, `f₀ = ∑_i f₀_i` and `a = c̄`;
   `f` has vanishing constant terms (`hasVanishingConstantTerms_sum`) and
   `f = (ψ_E ∘ det) f₀`.
3. *Matching at elliptic points.* Let `γ ∈ H` with `ι(γ)` regular semisimple and elliptic.
   Then `γ` is regular semisimple and elliptic in `H`
   (`isRegularSemisimple_of_restrictionEmbedding`,
   `isRegularElliptic_restrictionEmbedding_iff`), and `κ(det t) = 1` on the centralizer of
   `ι(γ)` (`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`).
   - On `G`, `kappaOrbitalIntegral_windowCoefficient` gives a twisted character value `Θ_G` of
     `(π, A)` at `ι(γ)` with `vol_w(T_G) · Λ^G_κ(φ, ι γ) = ψ_F(det ι γ) w(ι γ) conj Θ_G`,
     because `d_G⁻¹ ᾱ B_π(u_G, u_G) = 1`.
   - On `H`, the same lemma with `κ = 1` and `A = 1` (and `kappaOrbitalIntegral_one`) gives
     character values `Θ_i` of `P_i` at `γ` with
     `vol_w(T_H) · Λ^H(f'_i, γ) = ψ_E(det γ) w(γ) conj(c Θ_i)`, because
     `δ_i⁻¹ β̄_i B_τ(u_H, u_H) = c`. By `hasTwistedCharacterValue_one_iff` and
     `hasCharacterValue_comp_continuousMulEquiv_iff`, `Θ_i` is a character value of `τ` at
     `σ₀^i(γ)`.
   - `Λ^H(f, γ) = ∑_i Λ^H(f'_i, γ)` by `orbitalIntegral_finset_sum_of_window`, with the
     scalar `ϖ` in the centralizer, `integral_determinantWindow_glCentralizer_ne_zero` and
     `hasCompactSupport_windowCoefficient_orbit`.
   - The two window volumes agree: the centralizer measure on `G` is the image of the one on
     `H` (a hypothesis of `AreKappaMatching`), and `w(ι t) = w(t)`.
   - The character identity of the lift at `γ` is
     `Δ(γ) conj Θ_G = c̄ ∑_i conj Θ_i`. It is `IsKappaLift.ellipticCharacter_of_localTests`
     (module `Langlands.BaseChange.CyclicInductionLocalCharacterTrace`) applied to the
     localized matching tests of `exists_localizedKappaMatchingTests` (module
     `Langlands.BaseChange.CyclicInductionLocalizedTests`): the trace identity of the lift on
     test functions concentrated near `ι(γ)` and near the conjugates `σ₀^i(γ)` gives the
     identity of character values (Henniart–Herb 3.11).
   Using `ψ_F(det ι γ) = ψ_E(det γ)` and `w(ι γ) = w(γ)`, both
   `vol_w(T_H) · Δ(γ) Λ^G_κ(φ, ι γ)` and `vol_w(T_H) · Λ^H(f, γ)` equal
   `ψ_E(det γ) w(γ) c̄ ∑_i conj Θ_i`. Cancelling the nonzero volume gives the matching.
4. *Matching at the other points.* If `ι(γ)` is regular semisimple but not elliptic, then `γ`
   is not elliptic in `H`. `Λ^G_κ(φ, ι γ) = 0` because `φ` is a cusp form
   (`kappaOrbitalIntegral_eq_zero_of_not_regularElliptic`, module
   `Langlands.BaseChange.KappaNonellipticOrbitalVanishing`), and `Λ^H(f, γ) = 0` by
   `cuspFormOrbitalVanishing`.
5. *Traces.* `distribution_sum_normWindowCoefficient` applied to the `P_i`, the functionals
   `β_i B_i(u_H, ·)` and the functions `f₀_i` gives
   `tr (τ ∘ σ₀^j)(f₀) = δ_j⁻¹ β_j B_τ(u_H, u_H) = c̄` for every `j < d`.

### Real twist (section `Final`)

`cyclicInductionSupercuspidalCuspFormMatching_of_lift`: let `τ` be as in the target statement.

1. `exists_unitary_realPowerTwist` gives a real `t` such that
   `τ_u = τ ⊗ |det|_E^t` is irreducible, supercuspidal and unitarizable. It is isomorphic to
   none of its conjugates (`nonempty_equiv_conjugate_realPowerTwist_iff`) and square-integrable
   modulo the centre (`isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal`).
2. `CyclicInductionDiscreteSeriesLiftStatement` gives an irreducible unitarizable `κ`-lift `π`
   of `τ_u`, and `CyclicInductionKappaLiftSupercuspidalStatement` shows that `π` is
   supercuspidal.
3. `cyclicInductionCuspFormMatching_of_unitaryLift` with `ψ_F = |·|_F^t` and
   `ψ_E = |·|_E^t` (`realPowerCharacter_determinantNorm_restrictionEmbedding`,
   `isLocallyConstant_realPowerCharacter_normalizedAbsUnits`) gives `φ`, `f₀`, `f` and `a`.
4. `f = |det|_E^t · f₀` is `characterMultiplyTest` of `f₀` by the character `|det|_E^t`, whose
   kernel is open. Since `|det σ₀^k(g)|_E = |det g|_E`
   (`realPowerCharacter_determinantNorm_entrywiseAut`), the twist of `τ ∘ σ₀^k` by this
   character is `τ_u ∘ σ₀^k`, and `twistedDistribution_twist_eq_comp` gives
   `tr (τ ∘ σ₀^k)(f) = tr (τ_u ∘ σ₀^k)(f₀) = a` for `k < d`. The case `k = 0`
   (`comp_entrywiseAut_one_eq`) gives `tr τ(f) = a`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`:
  §§3.1–3.6, printed pp. 139–141 (embedding, transfer factor, matching); 3.7, printed
  pp. 141–142 (`κ`-lifts); 3.9–3.11, printed pp. 143–146 (twisted characters and the character
  relation on the elliptic set); Proposition 5.5, printed pp. 152–153; Theorem 8.1 (A)(i),
  printed p. 173.
- P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales
  simples p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann,
  1984: Introduction §g, printed pp. 36–37 (Schur relations; in §g(a), printed p. 37, the
  elliptic orbital formula for coefficients and the vanishing of orbital integrals of
  coefficients at regular nonelliptic elements). Step 4 of
  `cyclicInductionCuspFormMatching_of_unitaryLift` uses the `κ`-weighted vanishing for all
  functions with vanishing constant terms,
  `kappaOrbitalIntegral_eq_zero_of_not_regularElliptic`. It is proved by a two-block
  constant-term argument through `integral_unipotent_conj_eq_zero` and
  `integral_leftQuotient_eq_zero_of_integrable_twoBlock` (see its page,
  `Langlands/BaseChange/KappaNonellipticOrbitalVanishing.md`), with the determinant weight of
  Henniart–Herb §3.4, printed p. 140.

The construction follows the sketch in the paired page of
`CyclicInductionSupercuspidalCuspFormMatchingStatement`, with two differences in the
implementation. Formal degrees are taken relative to the window measures on the central
quotients, so no comparison of measures modulo `F^×` and modulo `E^×` is needed. In the trace
computation, the conjugates of `τ` are separated by Schur orthogonality using only their common
character on the powers of the scalar `ϖ`.

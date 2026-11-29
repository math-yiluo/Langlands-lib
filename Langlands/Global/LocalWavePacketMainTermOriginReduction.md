# Reduction of the value at the origin of the `(G, M)`-family of Lapid's main terms

Module `Langlands.Global.LocalWavePacketMainTermOriginReduction` states and proves

`WavePacketMainTermOriginReductionStatement :=
IntertwiningSquareIntegrableExpansionStatement → WavePacketMainTermOriginStatement`

(theorems `wavePacketMainTermOrigin_of_expansion` and `wavePacketMainTermOriginReduction`). The
target `WavePacketMainTermOriginStatement` (module
`Langlands.Global.LocalWavePacketMainTermOriginStatement`) is the second clause of
`WavePacketMainTermFamilyStatement`. The result is conditional on its one premise,
`IntertwiningSquareIntegrableExpansionStatement` (module
`Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement`, after Lapid's working
hypothesis of §2), which this file does not prove. For `φ ∈ A^2_P` the premise gives finitely many
`ψ i ∈ A^2_Q` and coefficients `coeff i`, meromorphic in linear coordinates with one common
domain of holomorphy `D` that contains the whole imaginary subspace
`Set.range (imaginaryParameter F P)`, such that `M(w, λ)φ = ∑ i, coeff i λ • ψ i` for `Re λ`
sufficiently regular. The proof uses the finite meromorphic expansion and the domain `D`, but not
the inclusion of the imaginary subspace in `D`. Continuity at the imaginary point comes instead
from the coefficients that the hypotheses of the target supply (step 8 below).

The other input, the adjunction of the continued intertwining operators
`IntertwiningContinuedAdjunctionStatement` (Mœglin–Waldspurger II.1.8 and IV.1.9 (e)), is used
through the Library theorem `intertwiningContinuedAdjunction_of_inputs` applied to the proved
theorems `intertwiningConvergentAdjunction` and `intertwiningReflectedRegionAgreement`, so it is
not a premise.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`,
§8, p.328 (PDF page 337). After reducing to `P' = P`, Lapid finds that the value at `Λ = 0` of
the coefficient `d_Q(λ; Λ)` (`Λ = sλ' − λ`, `s ∈ Ω(P, P)`) is
`(φ(λ + μ), M(s, s⁻¹λ) φ'(s⁻¹λ + μ))_P`. He identifies the integral of the sum over `s` of these
values with the right side of (4), p.314, "by adjointness and change of variable". The adjointness
step is the identity that this module derives from its premise, for associate `P`, `P'`. The
operators and the functional equations are those of J. Arthur, Amer. J. Math. 104 (1982), §1
(`arthur-1982-eisenstein-distributions-II`). Lapid works with vectors of `A^2_P`; the Lean
statement concerns the finite expansions supplied in the hypotheses, so the proof also has to
relate those expansions to the operators, on open sets of parameters, and to pass from a dense
set of parameters to the imaginary point. Those steps are not in the source.

## Helper declarations (namespace `Langlands.Global.MainTermOrigin`)

- `eqOn_of_region`: two functions meromorphic in coordinates, with domains `S` and `T`, that
  agree wherever a predicate `Q` holds, where `Q` holds on a nonempty open subset of some
  linear chart, agree on `S ∩ T` (uniqueness of continuation,
  `IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open`).
- `isMeromorphicInCoordinatesOn_sum_mul_const`: `λ ↦ ∑ i, f i λ · c i` with constants `c i` is
  meromorphic with domain `⋂ _ : Fin m, D` when every `f i` has domain `D` (for `m = 0` the
  domain is the whole space).
- `isMeromorphicInCoordinatesOn_sum_mul`: `λ ↦ ∑ i, b i λ · c i λ` with entire `b i` and `c i`
  of domain `D`, open and dense in coordinates, is meromorphic with domain `D`.
- `isMeromorphicInCoordinatesOn_combinedCoeff`: the coefficients `combinedCoeff kk c` of the
  concatenation of finitely many expansions (`combinedFamily`, `combinedCoeff`,
  `sum_combinedCoeff_mul` of `Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction`)
  are meromorphic with the common domain `⋂ l, ⋂ _ : Fin (kk l), E l`, which is open and dense.
- `le_sum_abs`: each of finitely many reals is at most the sum of their absolute values (one
  regularity threshold for finitely many expansions).
- `integrable_inducedInnerProductIntegrand_sum_sum`, `integrable_inducedInnerProductIntegrand_sum_right`:
  the integrand `AdelicGroupPoints.inducedInnerProductIntegrand` of `(·,·)_P` for finite
  combinations is integrable when the integrands of the pairs of summands are.
- `inducedInnerProduct_sum_left`: `(∑ i, x i • f i, h)_P = ∑ i, x i · (f i, h)_P` when the
  integrands of `(f i, h)_P` are integrable (from `inducedInnerProduct_sum_sum`).

## The core lemma `MainTermOrigin.inner_eq_of_expansion`

The lemma is stated for general presented parabolics `P = MU`, `P' = M'U'` (root presentations
`r`, `r'`, Levi projections `π`, `π'`), a Weyl conjugation `(w, cw)` from `P` to `P'`, a
maximal compact `K` with both Iwasawa decompositions, Haar measures `μM`, `μM'` compatible with
them, coordinates `e` and `e₂ = w ∘ e`, and a weight `β` with `∫ β = 1`. The regions where the
given expansions hold are abstract predicates `Reg R` on parameters of `P` and `Reg' R` on
parameters of `P'`; the hypothesis `hReg` (resp. `hReg'`) says that for all thresholds `R₀`,
`R₁` there is a nonempty open subset of some linear chart on which both `Reg R₀` and
`R₁`-regularity for `r` (resp. `r'`) hold. The data are:

- `Φ(λ) = ∑_{l₀} b l₀ λ · v l₀` and `Φ'(ν) = ∑_{l₁} b' l₁ ν · v' l₁`, with `v l₀ ∈ A^2_P`,
  `v' l₁ ∈ A^2_{P'}` and entire `b`, `b'`;
- the expansion `∑_{l₀} b l₀ λ · M(w, λ)(v l₀) = ∑_a coeff a λ · ψ a` in `A^2_{P'}` on `Reg R`,
  with `coeff` holomorphic on `DM`;
- `(w₀, c₀)` from `P` to `P` with `weylParameter l c₀ π = id`, and the expansion
  `∑_{l₀} b l₀ λ · M(w₀, λ)(v l₀) = ∑_a coeffS a λ · ψS a` in `A^2_P` on `Reg R`, with `coeffS`
  holomorphic on `DMS`;
- `(w₁, c₁)` from `P'` to `P` with `weylParameter l' c₁ π ∘ weylParameter l cw π' = id`, and the
  expansion `∑_{l₁} b' l₁ ν · M(w₁, ν)(v' l₁) = ∑_a coeffS' a ν · ψS' a` in `A^2_P` on
  `Reg' R`, with `coeffS'` holomorphic on `DMS'`.

The conclusion is the identity of `WavePacketMainTermOriginStatement` at `λ = i x` with
`λ ∈ DM`, `λ ∈ DMS`, `wλ ∈ DMS'`. The proof:

1. *Structure.* `IsIso (subgroupMultiplication l iU)` and the same for `P'` come from the
   presentations (`ParabolicRootPresentation.isIso_subgroupMultiplication_of_radical`);
   `(w⁻¹, cw⁻¹)` is a Weyl conjugation from `P'` to `P` (`IsWeylConjugation.inv`); `λ ↦ wλ` is
   a complex linear equivalence `We` (`AdelicGroupPoints.exists_weylParameter_linearEquiv`).
2. *`M(w₀, λ)` is the identity.* Since `weylParameter l c₀ π = id = weylParameter` of the
   trivial conjugation (`isWeylConjugation_one`, `weylParameter_one_self`),
   `IsIwasawaCompact.intertwiningOperator_eq_of_weylParameter_eq` replaces `(w₀, c₀)` by the
   identity, and `IsIwasawaCompact.intertwiningOperator_one_self` gives
   `M(w₀, λ)(v l₀) = v l₀` for every `λ`.
3. *`M(w₁, ν) = M(w⁻¹, ν)`.* From the inverse relation and
   `weylParameter_weylParameter_of_inv`, `weylParameter l' c₁ π = weylParameter l' cw⁻¹ π`, so
   the two operators agree on each `v' l₁` by
   `IsIwasawaCompact.intertwiningOperator_eq_of_weylParameter_eq`.
4. *Forward and backward expansions.* The premise, applied to each `v l₀` with `(w, cw)`, gives
   `M(w, λ)(v l₀) = ∑_y cF l₀ y λ · ψF y` for `λ` `R₀ l₀`-regular for `r`, with `ψF y ∈ A^2_{P'}`;
   applied to each `v' l₁` with `(w⁻¹, cw⁻¹)` it gives
   `M(w⁻¹, ν)(v' l₁) = ∑_y cB l₁ y ν · χB y` for `ν` `RB l₁`-regular for `r'`, with
   `χB y ∈ A^2_P`. The finitely many expansions are concatenated into the single families `ψF`
   and `χB` (`combinedFamily`, `combinedCoeff`), with coefficients holomorphic on the open dense
   sets `DF` and `Ec`. The two `choose` steps that extract these expansions also receive the
   premise's inclusions of the imaginary subspaces in the domains of holomorphy; the proof does
   not use them.
5. *Adjunction.* `intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
   intertwiningReflectedRegionAgreement`, applied for each `l₀` to `v l₀`, its forward expansion,
   the family `v'` and the backward expansions, gives an open dense set `S₀ l₀ ⊆ ℂⁿ` of chart
   points `s` at which, for `λ = realChart e s`, `ν = w(−λ̄)` and all constants `c`,
   `(∑_y cF l₀ y λ · ψF y, ∑_{l₁} c l₁ · v' l₁)_{P'} =
   (v l₀, ∑_y (∑_{l₁} c l₁ · cB l₁ y ν) · χB y)_P` whenever the integrand on the right is
   integrable.
6. *Three identities of expansions*, each proved on an open set of parameters inside the
   regions and extended by `eqOn_of_region` to the common domain of holomorphy (the regions come
   from `hReg`, `hReg'` with the threshold `∑ |R₀ l₀|` or `∑ |RB l₁|` from `le_sum_abs`):
   (I) `∑_a coeffS a λ · ψS a = Φ(λ)` on `⋂ _ : Fin mS, DMS`, by step 2;
   (II) `∑_a coeffS' a ν · ψS' a = ∑_y (∑_{l₁} b' l₁ ν · cB l₁ y ν) · χB y` on
   `(⋂ _ : Fin mS', DMS') ∩ Ec`, by step 3 and the backward expansions;
   (III) `∑_a coeff a λ · ψ a = ∑_y (∑_{l₀} b l₀ λ · cF l₀ y λ) · ψF y` on
   `(⋂ _ : Fin mψ, DM) ∩ DF`, by the forward expansions.
   Each side is evaluated at a fixed point `g`, so these are identities of scalar functions.
7. *The identity off the imaginary point* (`key`). For `λ` in the domains of (I) and (III),
   `ν` in the domain of (II), and the adjunction of step 5 at `(λ, ν)`, the left side of the
   conclusion equals, by sesquilinearity (`inducedInnerProduct_sum_sum`) and (I), (II),
   `(Φ(λ), ∑_y (∑_{l₁} b' l₁ ν · cB l₁ y ν) · χB y)_P`; by linearity in the first argument,
   the adjunction with `c = b' · ν`, linearity again and (III) it equals
   `(∑_a coeff a λ · ψ a, Φ'(ν))_{P'}`, and sesquilinearity gives the right side of the
   conclusion with `b' l₁ ν` in place of `b' l₁ (wλ)`. All integrands involved are integrable
   because the forms are square-integrable
   (`InducedInnerProductIntegrable.integrable_inducedInnerProduct_integrand`).
8. *Density and continuity.* In the chart `realChart e`, let `S` be the set of `s` with
   `λ_s = realChart e s` in the domains of (I) and (III), `w(realChart e (−s̄))` in the domain
   of (II), and `s ∈ ⋂ l₀, S₀ l₀`. It is dense: it is a finite intersection of open dense sets
   (`s ↦ −s̄` is the homeomorphism `negConjHomeomorph`, and `We` is a linear equivalence). Let
   `Lf(s)` and `Rf(s)` be the two sides of the conclusion with `λ = λ_s` and `wλ` replaced by
   `w(realChart e (−s̄))`. By step 7, `Lf = Rf` on `S`. At
   `s₀ = (realChart e)⁻¹(i x)` the coordinates are imaginary (`realChart_symm_imaginary_re`), so
   `−s̄₀ = s₀`; the coefficients `coeffS`, `coeff` are continuous at `s₀` because
   `i x ∈ DMS ∩ DM`, `coeffS'` because `w(i x) ∈ DMS'`, and `b'` is entire
   (`IsMeromorphicInCoordinatesOn.continuousAt_comp`). Hence `Lf − Rf` is continuous at `s₀`
   and vanishes on the dense set `S`, so it vanishes at `s₀` (`eq_of_continuousAt_of_dense`),
   which is the conclusion.

The set `S` need neither meet nor avoid the imaginary subspace; only its density and the
continuity of the coefficients at `i x` are used. The premise makes the forward and backward
expansions of step 4 holomorphic on the imaginary subspaces as well, but the argument does not
need this: their coefficients enter only on the dense set `S`, and continuity at `s₀` uses only
`coeffS`, `coeffS'`, `coeff` and `b'` from the hypotheses of the target.

## The wrapper `wavePacketMainTermOrigin_of_expansion`

Given the data of `WavePacketMainTermOriginStatement`, the core lemma is applied to
`P = P_J`, `P' = P_{J'}` with:

- the root presentations `fam.rootPresentation` of the standard parabolic family
  `fam = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, whose parabolic subgroups
  are definitionally the schemes `Standard.parabolicScheme i ν J.roots`, with their unipotent
  radicals (`fam.isUnipotentRadical`) and split components;
- `(w, cw) = (w tw, cw tw)`, `(w₀, c₀) = (wS J t₀, cwS J t₀)`, `(w₁, c₁) = (wS' J t', cwS' J t')`,
  the expansions of the hypotheses for the indices `j`, `j'`, and
  `Reg = IsStandardRegularParameter D J.roots`, `Reg' = IsStandardRegularParameter D J'.roots`.

The region hypothesis `hReg` holds: for thresholds `R₀`, `R₁`,
`StandardParabolicFamily.exists_isRegularParameter_of_coroot_lt` gives `R₂` such that coroot
pairings above `R₂` imply `R₁`-regularity for the root presentation (after identifying
`restrictToTorus` with `fam.torusRestrictReal`), and `ArthurTruncation.standardRegularRegion`
gives a nonempty open set of standard regular parameters for the threshold `max R₀ R₂` in a
chart from a basis. The theorem `wavePacketMainTermOriginReduction` is
`wavePacketMainTermOrigin_of_expansion`.

## Scope

The theorem is conditional on `IntertwiningSquareIntegrableExpansionStatement`, taken as
published: finite expansions in `A^2_Q` whose coefficients have a common domain of holomorphy
containing the imaginary subspace. Of this premise the proof uses the expansions and the
meromorphy of their coefficients; it does not use the holomorphy on the imaginary subspace. It
proves only the second clause of `WavePacketMainTermFamilyStatement`, and it uses neither the
cocycle relation nor unitarity.

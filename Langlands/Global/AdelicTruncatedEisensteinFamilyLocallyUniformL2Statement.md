# Truncated Eisenstein families: `L²` bounds locally uniform in the truncation parameter

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Statement` states one
proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`. The file
states the proposition and does not prove it.

## The proposition

The proposition quantifies over every number field `F`, connected reductive `G`, maximal split
torus `i`, generic cocharacter `ν`, and then over **every** subgroup `K` of `G(𝔸)` with

- `IsMaximalCompactSubgroup F G K`, and
- compatibility of `P_0(𝔸) ∩ K` with the positive torus of every Siegel setup
  (`AdelicSiegelFactors.IsPositiveTorusCompatible`),

and over all `D`, `hρ`, `hK₀`, `hK`; the Iwasawa decompositions `P_0(𝔸)K = G(𝔸)` and
`Q(𝔸)K = G(𝔸)` for standard `Q` enter through the hypotheses `hK₀` and `hK`. So `K` ranges over
the subgroups with the four conditions of
[`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`](AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement.md).

The remaining binders are those of the third conjunct of that proposition, copied word for word:
a closed matrix realization `rho` with the smoothness data `hsmooth`, `hcalc`, a Haar measure
`μ₁` on `G(𝔸)¹`, a standard parabolic `P = P_J`, square-integrable induced forms `v_1, …, v_q`
(`IsSquareIntegrableInducedForm` with respect to `K`), entire coefficients `b_l`
(`IsMeromorphicInCoordinatesOn (b l) Set.univ`: meromorphic with domain of holomorphy the whole
parameter space), a family `E`
meromorphic in the parameter with domain of holomorphy `DE` that equals
`∑_l b_l(λ) E_P(v_l, λ)` (the Eisenstein series formed with `K`) for the parameters with
`R < ⟨Re λ, α^∨⟩` for all `α ∈ Δ_0 ∖ J` and some `R` (`IsStandardRegularParameter D J.roots R`),
coordinates `e : ℝⁿ ≃ 𝔞_P^*` and a compact set `C ⊆ ℝⁿ` with `i e(x) ∈ DE` for `x ∈ C`. With
`μQ` the measure on `G(F) \ G(𝔸)¹` induced by `μ₁` and `ΛE T x = Λ^T E(i e(x))` (the truncation
`normOneTruncation` with respect to `K`, evaluated at a representative of each coset), the
conclusion is:

there is `c₀` such that for every `k`, every real linear map `φ : ℝ^k → V T` and every compact
`U ⊆ ℝ^k` with `c₀ < β(φ y)` for all `y ∈ U` and all simple relative roots `β`, there is one
`B` with

- `ΛE (φ y) x ∈ L²(G(F) \ G(𝔸)¹, μQ)` and
- `∫ |ΛE (φ y) x|² dμQ ≤ B`

for all `y ∈ U` and `x ∈ C`.

### Compact sets of truncation parameters

The real vector space `V T = ℝ ⊗ X_*(T)` of truncation parameters has no topology instance
under the imports of this module, so compact sets of truncation parameters are given as images
`φ(U)` of compact sets `U ⊆ ℝ^k` under real linear maps. Since `V T` is finite-dimensional,
taking for `φ` a linear isomorphism `ℝ^k ≅ V T` shows that every compact set of `V T` (for its
unique Hausdorff vector space topology) is of this form; allowing arbitrary linear `φ` changes
nothing, since `φ(U)` is again compact, and is convenient for parametrized families such as
`t ↦ u + ∑_j t_j w_j`.

### Relation to `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`

- With `k = 1`, `φ(y) = y_0 · T` and `U = {1}`, the conclusion gives, for every `T` with
  `c₀ < β(T)` for all simple relative roots `β`, the square integrability and the `L²` bound of
  the third conjunct of that proposition, for every `K` with the four conditions. The joint
  almost everywhere strong measurability of `(x, y) ↦ Λ^T E(i e(x))(y)` required there is not
  part of this proposition.
- That proposition asserts the existence of one `K` with the four conditions; this proposition
  is universal in `K`. So it applies to any subgroup with the four conditions that another
  argument supplies, without knowing that it is the subgroup of that proposition.
- The bound is uniform for `T` in compact sets of sufficiently regular parameters, not only for
  each `T` separately.

## Sources

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.4
  (pp. 95–96) and its proof (pp. 96–97), for a truncation parameter `T` fixed in the section.
  For a Siegel set `𝔖` in `G(𝔸)¹`, positive integers `N'`, `N` and an open compact subgroup
  `K_0` of `G(𝔸_f)` there are a finite set `{X_i}` in `𝒰(𝔤(ℝ)¹ ⊗ ℂ)` and a positive integer
  `r` such that for every measure space `(S, dσ)` and every measurable function `φ(σ, x)` from
  `S` to `C^r(G(ℚ) \ G(𝔸)¹ / K_0)` and every `x ∈ 𝔖`,
  `∫_S |Λ^T φ(σ, x)| dσ ≤ ∑_i sup_{y ∈ G(𝔸)¹} (∫_S |R(X_i)φ(σ, y)| dσ · ‖y‖^{−N}) · ‖x‖^{−N'}`.
- J. Arthur, *An introduction to the trace formula*, in: J. Arthur, D. Ellwood, R. Kottwitz
  (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4
  (2005), registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page =
  printed page + 12): Proposition 13.2 (b) (p. 71), the same estimate in the form (13.5)–(13.6),
  `sup_{x ∈ 𝔖} (‖x‖^N ∫_Ω |Λ^T φ(ω, x)| dω) ≤ sup_{y} (‖y‖^{−N_0} ∑_i ∫_Ω |R(X_i)φ(ω, y)| dω)`,
  with the sum over `i` inside the supremum, for the suitably regular points `T ∈ 𝔞_0^+` for
  which `Λ^T` is defined (p. 68), and an outline of the proof. §4, p. 24: the suitable maximal
  compact subgroup `K = ∏_v K_v` with `G(𝔸) = P_0(𝔸)K` that is fixed throughout.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  the Working hypothesis (p. 312). For `φ ∈ 𝒜²_P` and `λ_0 ∈ 𝔞^*_{P,ℂ}` there are an open
  neighbourhood `N` of `λ_0` and integers `n`, `m` such that
  `[∏_{α ∈ R(T_M, U)} ⟨λ − λ_0, α^∨⟩]^m E(·, φ, λ)` is a holomorphic function from `N` to the
  Fréchet space of smooth functions on `G \ G(𝔸)` with finite norms
  `sup_{g ∈ 𝔖} |[R(X)f](g)| ‖g‖^{−n}`, `X ∈ 𝒰(𝔤_ℂ)`. On p. 311 Lapid fixes `K` in good position
  relative to `M_0`, defines `𝒜²_P` through the covariance `φ(ag) = δ_P(a)^{1/2} φ(g)`,
  `a ∈ A_M`, and forms `E_P(g, φ, λ) = ∑_{γ ∈ P \ G} φ_λ(γg)` with `φ_λ(g) = φ(g) e^{⟨λ, H_P(g)⟩}`.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: §2.1, p. 190, fixes a maximal
  compact subgroup `K` of `G(𝔸)` in good position with respect to `M_0`, with a reference to
  Mœglin–Waldspurger I.1.4.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-spectral-decomposition`
  (chapter file `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`): I.1.4, p. 4, the conditions
  (i) and (ii) on `K` quoted in the section on the compact subgroup below, and the remark on
  p. 5 that (ii) is useful but not indispensable.

## Derivation

The proposition is derived from these sources; none of them states it in this form.

**Fixed `T`.** The derivation of the `L²` bound in the third conjunct of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, given in the Markdown of
[`LocalTruncatedEisensteinFamilyUniformInnerProductStatement`](AdelicTruncatedEisensteinUniformAsymptoticsStatement.md),
runs as follows for one `T`:

- *Common level.* Each `v_l` is right invariant under an open compact subgroup of `G(𝔸_f)`;
  their intersection with the finite part of `K` is one open compact `K_0` under which every
  `E_P(v_l, λ)`, and by uniqueness of the continuation every `E(λ)`, `λ ∈ DE`, is right
  invariant.
- *Moderate growth.* By the Working hypothesis, near each `λ_0` the product of `E_P(·, v_l, λ)`
  with a power of root functionals is holomorphic into the Fréchet space above. Since
  `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` is holomorphic in `λ` on `DE` for every `g`, cancelling the
  root factors shows that `E` is holomorphic near each point of `DE` with values in that
  Fréchet space. Covering the compact set `{i e(x) : x ∈ C}` by finitely many such
  neighbourhoods bounds each seminorm `sup_g |R(X)E(i e(x))(g)| ‖g‖^{−n}` uniformly in `x ∈ C`.
- *Rapid decay.* Arthur's estimate with a one-point measure space then gives
  `|Λ^T E(i e(x))(g)| ≤ B_1 ‖g‖^{−N'}` for `g` in a Siegel set, with one `B_1` for all `x ∈ C`.
- *`L²` bound.* `G(F) \ G(𝔸)¹` is covered by the image of a Siegel set, on which `‖g‖^{−2N'}` is
  integrable for `N'` large; this gives square integrability and `∫ |Λ^T E(i e(x))|² dμQ ≤ B_T`
  for `x ∈ C`.

**Uniformity in `T`.** Neither Arthur 1980 nor Arthur 2005 states that the constant is uniform
in `T`; the uniformity is derived from the proof of Lemma 1.4 (pp. 94–97). In that proof the
operators `X_i` depend only on an integer `n` and on `K_0`, and `n` is dictated by the exponent
`N_1 = N' + N_2`. The parameter `T` enters only through the sets on which the cutoff functions
`F^1(δx, T)` and `σ_1^2(H_0(δx) − T)` are nonzero: on these, `δx = ac` with `c` in a compact set
and `a` in a fixed Siegel set of `M_2(𝔸)`, `‖a‖` is bounded by a fixed power of
`e^{β_I(H_0(a))}`, and the sum of these cutoffs over the rational cosets `δ`, bounded by
`∑_δ τ̂_1(H_0(δx) − T)`, is at most `C_2 ‖x‖^{N_2}` by Lemma 5.1 of J. Arthur, *A trace formula
for reductive groups I*, Duke Math. J. 45 (1978), 911–952. Each of these sets is described by
inequalities of the forms `ϖ(H − T) > 0` and `ϖ(H − T) ≤ 0` for linear forms `ϖ`, so it grows
monotonically as each `ϖ(T)` moves in one direction. For `T` in a compact set `φ(U)` of parameters beyond the threshold, replacing each `ϖ(T)` by
its extreme value over `φ(U)` enlarges each set to one independent of `T`, and the
constants `C_2`, `N_2` and the bounds for `c` and `a` obtained for the enlarged sets serve for
every `T ∈ φ(U)`. The remaining steps above do not involve `T`. This gives one `B` for all
`T ∈ φ(U)` and `x ∈ C`, which is the uniformity the proposition asserts.

## The compact subgroup `K`

Arthur fixes a suitable maximal compact subgroup `K = ∏_v K_v` with `G(𝔸) = P_0(𝔸)K`
(Arthur 2005, §4, p. 24), and Lapid fixes `K` in good position relative to `M_0` (p. 311); the
Eisenstein series, the Working hypothesis and the truncation are taken with respect to that `K`.
The proposition asserts its bound for every `K` with the four conditions, which is more than
the sources print. The following facts bear on this.

**Normalization.** The inducing forms are normalized as in Lapid §2 (p. 311): a form `φ` in
`𝒜²_P` satisfies `φ(ag) = δ_P(a)^{1/2} φ(g)` for `a ∈ A_M`, and
`E_P(g, φ, λ) = ∑_{γ ∈ P(F) \ G(F)} φ(γg) e^{⟨λ, H_P(γg)⟩}`; the twist is by `λ` alone. The
Library's `IsSquareIntegrableInducedForm` (module
`Langlands.Global.AdelicSquareIntegrableInducedForms`) imposes this covariance
(`IsSplitComponentEquivariant`), and `IsIwasawaCompact.eisensteinSeries` (module
`Langlands.Global.AdelicEisensteinSeries`) sums the twists `φ(g) e^{⟨λ, H_P^K(g)⟩}`, where `H_P^K`
is the height `IsIwasawaCompact.height` defined with `K`. Below, `E^K(φ, λ)` denotes this series.

**The family estimate.** The family estimate needs no more than the Iwasawa decomposition. The
Library's `Langlands.Global.ArthurTruncation.exists_isNormOneFamilyEstimate` (module
`Langlands.Global.ArthurNormOneFamilyEstimateProof`) proves Arthur's estimate (13.5)–(13.6), at
each `T` beyond a threshold, for every subgroup `K` with
`IsIwasawaCompact (Standard.parabolicHom i ν ∅) K`, that is `K` compact with
`P_0(𝔸)K = G(𝔸)`; the hypothesis `hK₀` provides this. Its proof follows Arthur's expansion of
the truncation into cutoff functions (`siegelSigmaCoefficient`) and constant terms, the
expansion on which the argument for uniformity in `T` above rests.

**Moderate growth.** The remaining input that depends on `K` is the moderate growth of the
Eisenstein series, which the Working hypothesis supplies for Lapid's `K`. Let `K'` be a maximal
compact subgroup with the four conditions at which the Working hypothesis is available (the
paragraph *Compact subgroups in the Library* below discusses such `K'`). Two changes of compact
lead from `K` to `K'`. For each, the Library proves the preservation of `𝒜²_P` and the
transformation of the Eisenstein series as separate statements.

- *Archimedean conjugation.* `exists_archimedeanConjugate_infinite_eq` (module
  `Langlands.Global.AdelicEisensteinFamilyCompacts`), applied to the maximal compact subgroups
  `K'` and `K`, gives an infinite adelic point `t` such that `K'' = t^{-1}Kt` is a maximal
  compact subgroup of `G(𝔸)` with the same infinite projection as `K'`. Its proof applies
  `InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy` (module
  `Langlands.Global.InfiniteAdelicMaximalCompactConjugacy`): any two maximal compact subgroups
  of `G(F_∞)` are conjugate by an infinite adelic point. `K''` is again Iwasawa
  (`IsIwasawaCompact.conjInv`). Then
  `IsIwasawaCompact.height_mul_conjInv` gives `H_P^{K''}(gt) = H_P^K(g) + H_P^{K''}(t)`, and
  `IsIwasawaCompact.eisensteinSeries_mul_conjInv` (module
  `Langlands.Global.AdelicEisensteinConjugateCompactProof`) gives
  `E^{K''}(φ, λ)(gt) = e^{⟨λ, H_P^{K''}(t)⟩} E^K(φ(·t), λ)(g)`. With `φ = v(·t^{-1})` this reads
  `E^K(v, λ)(g) = e^{−⟨λ, H_P^{K''}(t)⟩} E^{K''}(v(·t^{-1}), λ)(gt)`.
  Separately, `StandardParabolicFamily.isSquareIntegrableInducedForm_infiniteRightTranslate`
  (module `Langlands.Global.AdelicSquareIntegrableHeightConjugateCompact`) shows that the right
  translate `φ(·x)` of a form `φ` in `𝒜²_P` for `K` by an infinite adelic point `x` lies in
  `𝒜²_P` for `xKx^{-1}`; with `x = t^{-1}` this puts `v(·t^{-1})` in `𝒜²_P` for `K''`. So
  `g ↦ E(λ)(gt^{-1})` is the family for `K''` with inducing forms `v_l(·t^{-1})` and the entire
  coefficients `b''_l(λ) = b_l(λ) e^{−⟨λ, H_P^{K''}(t)⟩}`, where `b_l` are the coefficients of
  the given family for `K`. Right translation by the fixed element `t`
  changes the norm by bounded factors and conjugates the operators `R(X)` by `Ad(t)`, so
  moderate-growth bounds for one family, uniform on a compact parameter set, give such bounds
  for the other.
- *Finite change.* `K''` and `K'` are maximal compact subgroups with the same infinite
  projection, both Iwasawa for `P`. `StandardParabolicFamily.isSquareIntegrableInducedForm_of_compact_change`
  (module `Langlands.Global.AdelicSquareIntegrableCompactChange`) shows that the spaces `𝒜²_P`
  for `K''` and for `K'` coincide. The difference `Δ = H_P^{K''} − H_P^{K'}` takes finitely many
  values (`IsIwasawaCompact.finite_range_height_sub`), and
  `IsIwasawaCompact.exists_parameterTwist_clopen_decomposition` (module
  `Langlands.Global.AdelicEisensteinFiniteCompactChangeProof`) shows that its level sets are
  clopen and writes the twist for `K''` of `φ` as the sum over these values `d` of
  `e^{⟨λ, d⟩}` times the twist for `K'` of the restriction `φ_d = φ · 1_{Δ = d}`. The proof of
  `StandardParabolicFamily.HasSquareIntegrableHeightExpansion.of_compact_change` (module
  `Langlands.Global.AdelicSquareIntegrableHeightCompactChange`) shows that these restrictions of
  a form in `𝒜²_P` for `K'` are again in `𝒜²_P` for `K'`. On the level set `Δ = d` the twists
  for `K''` and for `K'` differ by the factor `e^{⟨λ, d⟩}`, so where the series for `K''`
  converges absolutely, so does the series for `K'` of each restriction, and summing the
  decomposition over `P(F) \ G(F)` gives `E^{K''}(φ, λ) = ∑_d e^{⟨λ, d⟩} E^{K'}(φ_d, λ)`.
  `eisensteinFiniteCompactOperatorComparison` (module
  `Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison`) proves an identity of this
  form for all sufficiently regular `λ`, with forms automorphic for `K'`. Applied to
  `φ = v_l(·t^{-1})` and combined with the first step, it gives, for sufficiently regular `λ`,
  `E(λ)(gt^{-1}) = ∑_l ∑_d b''_l(λ) e^{⟨λ, d⟩} E^{K'}(v_l(·t^{-1})_d, λ)(g)`, where
  `b''_l(λ) e^{⟨λ, d⟩} = b_l(λ) e^{⟨λ, d − H_P^{K''}(t)⟩}`; both exponential factors remain,
  also for `d = 0`. These coefficients are entire
  (`IsMeromorphicInCoordinatesOn.mul_exp`, module
  `Langlands.Global.AdelicEisensteinFamilyCompactChange`, where
  `FamilyRegularComparison.of_finiteCompactChange` performs the same conversion for another
  family statement). For each `g`, `λ ↦ E(λ)(gt^{-1})` is meromorphic with domain of
  holomorphy `DE`, so `g ↦ E(λ)(gt^{-1})` is a family for `K'`, with the same `DE`, inducing
  forms `v_l(·t^{-1})_d` and these coefficients.

Neither step involves the truncation, since the family estimate holds for every `K` with `hK₀`.

**Compact subgroups in the Library.** `StandardParabolicFamily.referenceIwasawaCompact` (module
`Langlands.Global.AdelicReferenceIwasawaCompact`) gives, for a fixed standard parabolic family,
a maximal compact subgroup `K'` of `G(𝔸)` with `P_0(𝔸)K' = G(𝔸)` for the minimal standard
parabolic `P_0` of the family, whose inverse image in every standard Levi subgroup `M_J(𝔸)` is
a maximal compact subgroup of `M_J(𝔸)`, and which is compatible with the positive torus of the
family's maximal split torus (the Siegel setup with `T_0 = T` and `j` the identity). For the
family with torus data `(T, i, ν)`, the coverage passes from `P_0` to every standard parabolic
`Q ⊇ P_0` by containment (`IsIwasawaCompact.of_range_le`, module
`Langlands.Global.AdelicGoodPositionIwasawaCompactProof`). The compatibility passes to every
Siegel setup `j : T_0 → T`, since `j` maps the positive torus of `T_0` into that of `T`
(`PositiveRealTorus.map_intrinsicSubgroup_le`, module
`Langlands.Global.PositiveRealTorusIntrinsic`). So `K'` has the four conditions.
`goodPositionIwasawaCompact` (same module as `of_range_le`) gives, for a parabolic `P`, a
standard family whose minimal standard parabolic lies in `P` and a maximal compact subgroup
`K_1` with `P(𝔸)K_1 = P_0(𝔸)K_1 = G(𝔸)` and maximal compact inverse images in all standard
Levi subgroups of that family; positive-torus compatibility is not among its conclusions.

Lapid fixes `K` in good position with respect to `M_0` (p. 311). Bernstein–Lapid (§2.1,
p. 190) fix such a `K` with a reference to Mœglin–Waldspurger I.1.4 (p. 4), whose conditions
are: (i) `G(𝔸) = P_0(𝔸)K`; (ii) for every standard parabolic subgroup `P = MU`,
`P(𝔸) ∩ K = (M(𝔸) ∩ K)(U(𝔸) ∩ K)`, and `M(𝔸) ∩ K` is a maximal compact subgroup of `M(𝔸)`.
The subgroup `K'` above has (i) and the maximality in (ii). The factorization
`P(𝔸) ∩ K' = (M(𝔸) ∩ K')(U(𝔸) ∩ K')` is not among the conclusions of
`referenceIwasawaCompact` or `goodPositionIwasawaCompact`. Mœglin–Waldspurger remark (p. 5)
that (ii) is useful but not indispensable. A proof that reduces the moderate growth for `K` to
the Working hypothesis at `K'` along the two steps above therefore has to establish that
factorization for `K'`, or check that the Working hypothesis holds for `K'` without it.

## Role

Lapid's proof of his Proposition 1 (§7, with Lemma 3 on p. 317) applies a decay lemma for
polynomial exponential functions that needs the truncated inner product
`J(T) = ∫ Λ^T E(λ) · conj(Λ^T E'(λ')) dμQ` bounded on compact neighbourhoods in the truncation
variable, uniformly in the parameters. With the Cauchy–Schwarz inequality, `|J(T)| ≤ √B √B'`
for `T` in a compact set, where `B` and `B'` are the bounds of this proposition for `E` and `E'`
on that set and on the compact parameter sets of the two families. Together with the polynomial
exponential form of `J − M`, where `M` is the main term, this is what the second conjunct of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` needs.

# Meromorphy of the constant terms of the main part and the remainder

Module `Langlands.Global.AdelicEisensteinPartsConstantTermMeromorphyReduction`, namespace
`Langlands.Global`.

## Statements

The module states the implication

```text
EisensteinPartsConstantTermMeromorphyReductionStatement :=
  RelativeEisensteinConstantTermMeromorphyStatement →
    EisensteinPartsConstantTermMeromorphyStatement
```

and proves it as `eisensteinPartsConstantTermMeromorphyReduction`.

`EisensteinPartsConstantTermMeromorphyOnCommonDomainStatement` gives both constant terms a
common holomorphy domain `D'` for each standard pair `R ≤ Q`. Here `DE` is the domain for
the Eisenstein family `E`, and `DM` is the domain for the coefficients `coeff S' t a`.
The domain `D'` contains every `λ ∈ DE ∩ DM` satisfying `w_t λ ∈ DR SQ S' t a` for all
nested indices `idx S' ≤ Q`, Weyl representatives `t`, and coefficient indices `a`.
At every adelic point, `Erel SQ S' t a` is meromorphic in coordinates with holomorphy domain
`DR SQ S' t a`. At sufficiently regular intrinsic parameters it agrees with the absolutely
summable relative series of every nested Levi presentation.
`eisensteinPartsConstantTermMeromorphyOnCommonDomain` derives this statement from
`RelativeEisensteinConstantTermMeromorphyStatement`.

- `EisensteinPartsConstantTermMeromorphyStatement` (module
  `Langlands.Global.AdelicEisensteinConstantTermPartsPremises`; Lapid 2011, p.322). Take the
  data in the statement, including the meromorphic family `E` with holomorphy domain `DE`
  that equals `∑_l b_l(λ) E_P(v_l, λ)` at sufficiently regular parameters, and the continued
  relative Eisenstein series `Erel SQ S' t a` with holomorphy domains `DR SQ S' t a`. For
  `SQ` a subset of the simple roots, put `Q = P_SQ` and define
  `M_Q(λ) = ∑_{S' ⊆ SQ} ∑_{t reduced for Q} ∑_a coeff S' t a λ · Erel SQ S' t a (w_t λ)` and
  `ℰ_Q(λ) = E(λ)_Q − M_Q(λ)`. Then for every standard `R ≤ Q` there is a set `D'` of
  parameters containing the imaginary points of `DE ∩ DM`, such that `λ ↦ M_Q(λ)_R(g)` and
  `λ ↦ ℰ_Q(λ)_R(g)` are meromorphic in coordinates with domain of holomorphy `D'` for every `g`.
- `RelativeEisensteinConstantTermMeromorphyStatement` (module
  `Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyStatement`; Bernstein–Lapid
  2024, Theorem 2.3, for the Levi `M_J`). With the compact subgroup and matrix data in that
  statement, take standard parabolics `P_L ⊆ P_J`, a square-integrable induced form `ψ`, and a
  function `E(μ)` that is meromorphic in coordinates with domain `D` pointwise on `G(𝔸)`.
  Assume the relative Eisenstein series `E^{P_J}_{P_L}(ψ, μ)` is absolutely summable and equals
  `E(μ)` at sufficiently regular intrinsic parameters. Then `E(μ)` is continuous and left
  `U_J(𝔸) M_J(F)`-invariant for `μ ∈ D`, and its constant terms along the standard `R ≤ J` are
  meromorphic in coordinates with domain `D`.

Lapid's formula preceding (12) computes the constant term along a smaller parabolic of a
relative summand, and (12) specifies the summands of the main part. The common-domain
statement isolates the scalar meromorphy used to continue the exponent inclusion (13).
The domain comes from the Library's coordinate meromorphy of constant terms, Weyl
pullback and finite sums.

The module also proves two auxiliary results:

- `StandardParabolicFamily.constantTerm_finsetSum_of_integrable` and
  `StandardParabolicFamily.constantTerm_finsetSum_smul_of_integrable`. Let `f_j` be finitely
  many functions whose constant-term integrands along `Q` are integrable. Then every finite
  sum `∑_j f_j` and every finite linear combination `∑_j c_j • f_j` has integrable constant-term
  integrands along `Q`, and its constant term is the corresponding sum, respectively linear
  combination, of the constant terms. The weighted lemma combines integrability of finite
  sums with `StandardParabolicFamily.constantTerm_finset_sum` from
  `AdelicEisensteinFamilyLinearity` for the equality. Coefficients equal to `1` give the
  unweighted lemma.

`StandardParabolicFamily.isMeromorphicInCoordinatesOn_sub` from
`AdelicEisensteinWeakBruhatReduction` gives meromorphy of the difference on a common
holomorphy domain.

## The proof

Fix the data of `EisensteinPartsConstantTermMeromorphyOnCommonDomainStatement`, `SQ` and a
standard `S ≤ Q`, where `Q = 𝓕.finsetIndex SQ` and `𝓕` is the standard parabolic family of the
maximal split torus. Write `C_S` for the constant term `𝓕.constantTerm S` along `P_S`.

1. *Regularity conditions.* Take the root presentation `r = 𝓕.rootPresentation (idx J)` of `P`.
   For every `R` there is `R'` such that every `R'`-regular parameter in the sense of
   `IsStandardRegularParameter D J.roots` is `R`-regular for `r`. This follows from
   `exists_isRegularParameter_of_coroot_lt` and the identification of `restrictToTorus` with
   `torusRestrictReal`.
2. *The Eisenstein family.* Let `R₀` be the radius from which `E` equals the finite sum of
   Eisenstein series. In a chart `e`, the set of `t` with `e t` regular for `max R' R₀` is open
   (`isOpen_setOf_isStandardRegularParameter`) and nonempty
   (`exists_isStandardRegularParameter`), and on it `E(e t) = ∑_l b_l(e t) E(v_l, e t)`.
   `EisensteinFamilyConstantTerm.eisensteinFamily_constantTerm` then shows three things. For
   `λ ∈ DE`, `E(λ)` is continuous and left `G(F)`-invariant. For every `g`, the constant term
   `λ ↦ C_S(E(λ))(g)` along the unipotent radical of `P_S` is meromorphic in coordinates with
   domain `DE`. The unipotent radical is smooth, connected and unipotent by
   `𝓕.isUnipotentRadical S`, and closed in `G` by `𝓕.closedU S`.
3. *The relative series.* Fix `S' ⊆ SQ`, `t` and `a`; then `idx S' ≤ Q`. The hypothesis on
   `Erel` gives meromorphy with domain `DR SQ S' t a` and agreement with the relative series at
   regular parameters, for every nested Levi parabolic. `standardNestedLeviParabolic` gives one.
   The Iwasawa property for the minimal standard parabolic is `hK` at the empty set of roots.
   `RelativeEisensteinConstantTermMeromorphyStatement` then gives two things. For
   `μ ∈ DR SQ S' t a`, `Erel SQ S' t a μ` is continuous and left `U_Q(𝔸) M_Q(F)`-invariant. For
   every `g`, `μ ↦ C_S(Erel SQ S' t a μ)(g)` is meromorphic in coordinates with domain
   `DR SQ S' t a`.
4. *Pullback along `w_t`.* The linear map `w_t = weylParameter … (cw S' t) (π S')` is
   surjective: `IsWeylConjugation.exists_weylParameter_inverse` gives a right inverse, using
   that the standard Levi subgroups are rational Levi subgroups
   (`Standard.parabolicStructure`). Then `surjectiveMeromorphicParameterPullback` makes
   `λ ↦ C_S(Erel SQ S' t a (w_t λ))(g)` meromorphic in coordinates with domain
   `w_t⁻¹ (DR SQ S' t a)`.
5. *The common domain.* Put
   `D' = DE ∩ ⋂_{(S', t, a)} {λ | S' ⊆ SQ → λ ∈ DM ∧ w_t λ ∈ DR SQ S' t a}`.
   It is open and dense in complex coordinates (`isOpenDenseInCoordinates_iInter_of_finite`).
   Each factor for `S' ⊆ SQ` is `DM ∩ w_t⁻¹ (DR SQ S' t a)`, and every other factor is
   the full parameter space. If the nested triple set is empty, the witness is `DE`.
   When `λ ∈ DE ∩ DM` and `w_t λ ∈ DR SQ S' t a` for every nested triple,
   each membership condition follows from `S' ⊆ SQ` implying `idx S' ≤ Q`.
6. *The main part.* Let `λ ∈ D'`. Every summand `Erel SQ S' t a (w_t λ)` with `S' ⊆ SQ` is
   continuous and `U_Q(𝔸) M_Q(F)`-invariant by step 3. So its constant-term integrand along
   `S ≤ Q` is integrable (`integrable_constantTermIntegrand_of_le`). By the linearity lemmas,
   `C_S(M_Q(λ))(g) = ∑_{S'} ∑_t ∑_a coeff S' t a λ · C_S(Erel SQ S' t a (w_t λ))(g)`.
   This sum is meromorphic in coordinates with domain `D'`:
   `IsMeromorphicInCoordinatesOn.mul` for each product (with `coeff` on `DM` and step 4),
   restriction to `D'` by `congr_mono`, and
   `UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum` for the sums. The argument works
   for any finite sets of Weyl representatives with `S' ⊆ SQ`; the proof applies it to the
   reduced ones that define `M_Q`.
7. *The remainder.* Let `λ ∈ D'`, so `λ ∈ DE`. By step 2, `E(λ)` is an element of
   `ContinuousRationalFunctions F G`. Two Library results apply to it:
   `hasIntegrableConstantTerm_constantTerm_of_le`, by which the constant term `E(λ)_Q` has
   integrable constant-term integrands along `S`, and the transitivity
   `constantTerm_constantTerm_of_le`, by which `C_S(E(λ)_Q) = C_S(E(λ))`. With
   `constantTerm_sub_of_integrable` and step 6,
   `C_S(ℰ_Q(λ))(g) = C_S(E(λ))(g) − C_S(M_Q(λ))(g)`. By step 2 the first term is meromorphic
   with domain `DE ⊇ D'`, and by step 6 the second with domain `D'`. So their difference is
   meromorphic in coordinates with domain `D'` (`isMeromorphicInCoordinatesOn_sub`).

The reduction to the imaginary-domain statement applies the common-domain theorem. For
`λ = i x ∈ DE ∩ DM`, `weylParameter_imaginaryParameter` identifies `w_t λ` with the
imaginary parameter of `realWeylParameter … x`. Each relative domain in this application
contains the corresponding imaginary axis, so the common-domain membership applies.

For the application on a dense imaginary domain, the Library theorem
`relativeEisensteinConstantTermMeromorphy` supplies the conditional theorem's premise.
If `DE`, `DM` and the relative domains have open dense traces in their imaginary
coordinates, the common domain contains an open dense subset of the source imaginary
parameters. The same imaginary parameter identity expresses the relative traces as
pullbacks along the real Weyl maps, which are linear equivalences by
`IsWeylConjugation.exists_realWeylParameter_linearEquiv`. In finite-dimensional
coordinates these are homeomorphisms, and the intersection uses finitely many traces.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
  Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`. See §6, printed
  p. 322 (volume PDF p. 331), for the formula preceding (12), the main-part sum (12) and
  the analytic continuation of (13).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
  `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`. See Theorem
  2.3(1), (6), printed p. 191, for the continuation and the root-hyperplane pole description.

# Steps of the splitting of constant terms of Eisenstein series

The module `Langlands.Global.AdelicEisensteinConstantTermPartsPremises` states six propositions
in the setting of `EisensteinConstantTermPartsStatement` (module
`Langlands.Global.AdelicEisensteinConstantTermPartsStatement`). They are the steps of Lapid's
argument for (12), (13) and Corollary 2 (2011, §6, pp.321–323) that the Library propositions
`RelativeEisensteinImaginaryContinuationStatement`, `ConstantTermAutomorphyStatement` and
`AutomorphicExponentDecompositionStatement` do not cover. The file states them and does not prove
them.

| Proposition | Content | Source |
| --- | --- | --- |
| `EisensteinFamilyImaginaryAutomorphyStatement` | a continued Eisenstein family is automorphic at imaginary points of its domain of holomorphy | Lapid, Proposition 6; Bernstein–Lapid, Theorem 2.3 (1) |
| `EisensteinPartsRegularExpansionStatement` | at regular parameters, the constant terms of `M_Q` and `ℰ_Q` along `R` are sums of polynomial orbits with Bruhat labels | Lapid, Proposition 4, (12), (13) |
| `EisensteinPartsConstantTermMeromorphyStatement` | these constant terms are meromorphic in the parameter and holomorphic at the imaginary points of `DE ∩ DM` | Lapid, p.322; Bernstein–Lapid, Theorem 2.3 |
| `PolynomialOrbitRegularContinuationStatement` | exponents at a point of holomorphy are values of the regular labels, with a count | Lapid, p.322 (analytic continuation of (13)) |
| `BruhatLabelRealPartStatement` | the real part of a Bruhat label lies in the closed negative cone, and vanishes only for cells with `s M_P s⁻¹ ⊆ M_R` | Lapid, Lemma 6 |
| `BruhatSlopeContractionStatement` | a Hermitian norm on `𝔞_{0,ℂ}^*` for which all slopes `λ ↦ [sλ]_R` are contractions | Lapid, Corollary 2 (the ball) |

## Notation and shared data

Throughout, `F` is a number field, `G` a connected reductive group scheme over `F` with a maximal
split torus `i : T → G` and a generic cocharacter `ν`, and `𝓕` is the standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`. `Δ_0` is the set of simple relative
roots (`simpleFinset ν hG hi`); a standard parabolic `P_S` is indexed by a subset `S ⊆ Δ_0`;
`𝔞_{P,ℂ}^* = X^*(P) ⊗ ℂ` is `ComplexCharacterParameter F P`, and `𝔞_0 = V T`. The parabolic
`P = P_J` carries the Eisenstein family, `Q = P_SQ` is the parabolic of the splitting, and
`R = P_S ⊆ Q` the parabolic of the constant term. `λ` is `R₀`-regular when
`⟨Re λ, α^∨⟩ > R₀` for all `α ∈ Δ_0 ∖ J` (`IsStandardRegularParameter`), with the coroots of the
root reflection data `D`.

The data of `EisensteinPartsRegularExpansionStatement` and
`EisensteinPartsConstantTermMeromorphyStatement` are those of `EisensteinConstantTermPartsStatement`,
with the same names: the maximal compact subgroup `K` (Iwasawa property `hK S` for every standard
parabolic, maximal compact Levi pullbacks), `rho`, `hsmooth`, `hcalc`, Levi retractions `π S`; the
family `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` with square-integrable `v_l`, entire `b_l`, `E` meromorphic
in coordinates with domain `DE`; the points `w S t` and Levi maps `cw S t` with injective parameter
maps `wpar S t` exhausting `weylParameterSet`; and the expansions
`∑_l b_l(λ) M(w_t, λ) v_l = ∑_a coeff S t a λ · ψ S t a` with square-integrable `ψ S t a` and
coefficients meromorphic with domain `DM`. In addition they take arbitrary functions `Erel` and
sets `DR` with the properties that `EisensteinConstantTermPartsStatement` asserts for the
continued relative Eisenstein series `E^Q_{P_S}(ψ S t a, ·)`: `DR` contains the imaginary axis,
`Erel` is meromorphic in coordinates with domain `DR`, it equals the convergent relative series
on an intrinsically regular region for every `NestedLeviParabolic` presentation of `P_S` in `Q`,
and it is automorphic on `Q` at imaginary parameters. For every `Q = P_SQ` and every parameter
`λ` both propositions then define

- `φM SQ λ = ∑_{S} ∑_{t : S ⊆ SQ, t reduced for Q} ∑_a coeff S t a λ · Erel SQ S t a (wpar S t λ)`,
  Lapid's main part `M_Q(φ, λ)` (12), with the reducedness filter `IsReduced` of the target
  statement;
- `φE SQ λ = (E λ)_Q − φM SQ λ`, the remainder `ℰ_Q(φ, λ)`.

## `EisensteinFamilyImaginaryAutomorphyStatement`

Data: the group data, `K` with the Iwasawa and Levi conditions, `D`, `rho`, `hsmooth`, `hcalc`,
and the Eisenstein family `(J, q, v, b, E, DE)` with the hypotheses of the target statement.

Conclusion: for every real parameter `x` with `i x ∈ DE`, `E(i x)` is automorphic on `G`
(`𝓕.IsAutomorphicOn … 𝓕.top`).

Origin: each `E_P(v_l, λ)` is holomorphic on `i𝔞_P^*` (Lapid 2011, Proposition 6, p.329) and,
wherever it is regular, an automorphic form (Bernstein–Lapid 2024, Theorem 2.3 (1)); `E` agrees
with `∑_l b_l E_P(v_l, ·)` wherever both are holomorphic.

## `EisensteinPartsRegularExpansionStatement`

Data: the shared data above, and standard Bruhat data `bruhat R : StandardBruhatConstantTermData
𝓕 (idx J) R` for every standard `R`.

Conclusion: for every `SQ ⊆ Δ_0` and every standard `R = P_S ≤ Q`, there are a radius `R₀` and a
degree `n`, and two finite lists of labels `λ ↦ L_k λ + c_k` (`L_k` linear from `𝔞_{P,ℂ}^*` to
`𝔞_{R,ℂ}^*`), one for `φM` and one for `φE`, such that at every `R₀`-regular `λ` the constant term
along `R` of `φM SQ λ` (respectively `φE SQ λ`) is `∑_k e_k` with
`HasPolynomialOrbit R (L_k λ + c_k) n e_k`. Each label is a Bruhat label (`IsLabel`): there are a
cell `s` of `bruhat R`, an index `l`, an `IsAutomorphicExponentDecomposition` `(es, ec)` of the
constant term of `v l` along the source `P_s` of the cell, and `μ ∈ es` with `ec μ ≠ 0`, such
that `L_k` is the slope `exponentSlope` of the cell and `c_k` its offset `exponentOffset` at
`μ + ρ_{P_s}`; that is, the label is `[s(μ + λ)]_R + ρ_R`. For the labels of `φM` every `sβ`,
`β ∈ Δ_0^P`, lies in the subgroup generated by `SQ` (`s M_P s⁻¹ ⊆ M_Q`); for those of `φE` this
fails.

Origin: Lapid 2011, Proposition 4 (p.321), and p.322: at regular `λ`, the constant term of
`E_P(φ, λ)` along `Q` is `∑_{w ∈ _QΩ_P} E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)`, the constant term along
`R ⊆ Q` of the summand of `w` is the sum of the summands of the `s ∈ ι_{Q,R}⁻¹(w)`, and the
summand of `s` has the exponents `[s(E_{P_s}(φ) + λ)]_R`. The terms with `w ∈ Ω(P; Q)` form
`M_Q`, and `ι_{Q,R}(s) ∈ Ω(P; Q)` exactly when `s M_P s⁻¹ ⊆ M_Q`. At regular `λ`, the reduced
`t` give the parameters `wλ` of the `w ∈ Ω(P; Q)`, `Erel` is the convergent relative series, and
`∑_a coeff S t a λ · ψ S t a = ∑_l b_l(λ) M(w_t, λ) v_l`.

## `EisensteinPartsConstantTermMeromorphyStatement`

Data: the shared data above.

Conclusion: for every `SQ ⊆ Δ_0` and every standard `R = P_S ≤ Q` there is a set `D'` of
parameters of `P` containing every imaginary point of `DE ∩ DM`, such that for every `g`, both
`λ ↦ (φM SQ λ)_R(g)` and `λ ↦ (φE SQ λ)_R(g)` are meromorphic in coordinates with domain of
holomorphy `D'` (`IsMeromorphicInCoordinatesOn`).

Origin: Lapid 2011, p.322 ("By analytic continuation (13) continues to hold whenever
`E_P(·, φ, λ)` and `M(w, λ)φ`, `w ∈ Ω(P; Q)`, are regular"). The Eisenstein series and the
relative Eisenstein series continue meromorphically with values in a space of functions of
uniform moderate growth (Bernstein–Lapid 2024, Theorem 2.3), on which the constant term along a
parabolic is continuous; the coefficients `coeff S t a` are meromorphic with domain `DM`.

## `PolynomialOrbitRegularContinuationStatement`

Data: the group data, `D`, a standard index `J` (the parabolic `P`), a standard index `S` (the
parabolic `R`), a family `Φ : 𝔞_{P,ℂ}^* → (G(𝔸) → ℂ)` with `λ ↦ Φ λ g` meromorphic in coordinates
with domain `DΦ` for every `g`, a point `λ₀ ∈ DΦ`, labels `L_k λ + c_k` (`k < m`) with a degree
`n` and a radius `R₀` such that at every `R₀`-regular `λ`, `Φ λ = ∑_k e_k` with
`HasPolynomialOrbit R (L_k λ + c_k) n e_k`, and a decomposition `Φ λ₀ = ∑_{κ ∈ es} h κ` with
`HasUnnormalizedExponent R κ (h κ)`.

Conclusion: `Φ λ₀ = ∑_j f_j` with `HasPolynomialOrbit R ν_j d_j f_j`, each `ν_j` equal to some
`L_k λ₀ + c_k`, and `∑_j (d_j + 1) ≤ m (n + 1)`.

Origin: the analytic continuation of (13) in Lapid 2011, p.322. For `a` in the positive split
component of `R`, acting by left translation `R(a)`, the function
`∏_k (R(a) − a^{L_k λ + c_k})^{n+1} Φ(λ)` vanishes for regular `λ`; it is a finite combination of
translates of `Φ(λ)` with entire coefficients, hence meromorphic, and so it vanishes at `λ₀`. For
`a` in general position the values `a^κ` of the finitely many exponents involved are distinct,
which forces every `κ` with `h κ ≠ 0` to be some `L_k λ₀ + c_k` and bounds its degree by
`(n + 1)` times the number of `k` with `L_k λ₀ + c_k = κ`, minus one.

## `BruhatLabelRealPartStatement`

Data: the group data, `K` with the Iwasawa and Levi conditions, `D`, `rho`, `hsmooth`, `hcalc`, a
standard index `J` (the parabolic `P`) and `φ ∈ 𝒜²_P` (`IsSquareIntegrableInducedForm`); a
standard index `S` (the parabolic `R`), standard Bruhat data `b` for `(P, R)` and a cell `s`; an
`IsAutomorphicExponentDecomposition` `(es, ec)` of the constant term of `φ` along the source
`P_s` of the cell, and `μ ∈ es` with `ec μ ≠ 0`.

Conclusion: there is a real linear form `a` on `𝔞_0` with

1. `a = ∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0`;
2. if `a = 0`, then `sβ` lies in the subgroup generated by `Δ_0^R` for every `β ∈ Δ_0^P`;
3. for every imaginary `λ = i x` and `ν = [sλ]_R + [s(μ + ρ_{P_s}) − sρ_{P_s}]_R + ρ_R` (the
   slope of the cell at `λ` plus its offset at `μ + ρ_{P_s}`), the real part of `ν − ρ_R`,
   restricted to `T` and paired with `𝔞_0` (`pair`, `restrictToTorus`), is `a`, and so is the
   real part of `X ↦ ⟨ν − ρ_R, (X − X_G)_R⟩` (`truncatedInnerProductExponent` with `ρ_R`).

Origin: Lapid 2011, Lemma 6 (p.322), stated for one Bruhat cell as
`SquareIntegrableBruhatExponentSignsStatement`: the real part of `sμ` on the split component of
the target `Q_s` of the cell is `∑_{α ∉ Δ_0^{Q_s}} y_α α` with `y_α ≤ 0`, and `y_α = 0` exactly
when `sβ` lies in the span of `Δ_0 ∖ {α}` for all `β ∈ Δ_0^P`. The slope is imaginary at
imaginary `λ`, and `ν − ρ_R` is `[s(μ + λ)]_R`. The projection `[·]_R` onto `𝔞_R^*` sends a
simple root `α ∉ Δ_0^R` to `α` plus a combination of `Δ_0^R` with nonnegative coefficients (the
simple roots of `M_R` have nonpositive inner products with `α`, and the inverse Cartan matrix of
`M_R` has nonnegative entries) and kills `Δ_0^R`; so the coefficients stay nonpositive, and the
coefficient of `α ∉ Δ_0^R` in `a` is `y_α`. If `a = 0`, all `y_α` with `α ∉ Δ_0^R` vanish, and
`sβ` lies in the intersection of the spans of `Δ_0 ∖ {α}`, `α ∉ Δ_0^R`, which is the span of
`Δ_0^R`. The form `a` kills `𝔞_G`, which gives the second description.

## `BruhatSlopeContractionStatement`

Data: the group data.

Conclusion: there are `m` and a linear isomorphism `e0` from `𝔞_{0,ℂ}^* = X^*(T) ⊗ ℂ` to
`EuclideanSpace ℂ (Fin m)` such that for all standard `P = P_I` and `R`, all standard Bruhat data
`b` for `(P, R)`, every cell `s` and every `λ ∈ 𝔞_{P,ℂ}^*`,
`‖e0 ([sλ]_R|_T)‖ ≤ ‖e0 (λ|_T)‖`, where `[sλ]_R` is the slope of the cell at `λ` and `|_T` is
the restriction of parameters to `T` (`parameterRestrict` along `torusToParabolic`).

Origin: the ball in Corollary 2 (Lapid 2011, p.323), which Lapid states for an unnamed norm. Take
the Hermitian norm of a Weyl-invariant inner product on `𝔞_0^*`. Restriction of a parameter of
`P` to the source `P_s` does not change its restriction to `T`, the Weyl conjugation of the cell
acts on `𝔞_{0,ℂ}^*` as an isometry, and `[·]_R` is the orthogonal projection onto `𝔞_{R,ℂ}^*`,
the orthogonal complement of the span of `Δ_0^R`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
  Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
  + 9): Proposition 4 (p.321); (12), (13), the maps `ι_{Q,R}` and Lemma 6 (p.322); Corollary 2
  (p.323); Proposition 6 (p.329).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1) (meromorphic
  continuation with values in functions of uniform moderate growth; automorphy wherever regular).

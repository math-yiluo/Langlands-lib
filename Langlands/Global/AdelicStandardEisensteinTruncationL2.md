# Locally uniform square integrability of truncated standard Eisenstein families

`NormOneTruncationStandardEisensteinFamilyL2Statement` concerns a
connected reductive group `G` over a number field `F`, a maximal split
torus with a generic cocharacter `ν`, relative root reflection data `D`
(which enter the standard regular chamber and the truncation), and a
maximal compact subgroup `K` of `G(𝔸)` with `P₀(𝔸) K = G(𝔸)` for the
minimal parabolic `P₀` and `P(𝔸) K = G(𝔸)` for one standard parabolic
`P`. The restriction `X^*(P₀) ⊗ ℝ → X^*(T) ⊗ ℝ` of real characters
from `P₀` to the maximal split torus `T` is assumed bijective (`hρ`);
the truncation `normOneTruncation` takes this bijection as a parameter. The
statement quantifies over every closed matrix realization `rho` of `G`
(`IsClosedSubgroup rho`), with its smoothness of relative dimension `d`
and adelic differential data (`hsmooth`, `hcalc`), and over every Haar
measure `μ₁` on `G(𝔸)¹`.

The family consists of finitely many square-integrable inducing forms
`v_l` on `P` (`IsSquareIntegrableInducedForm` for `rho`, `hsmooth`,
`hcalc` and `K`), entire scalar coefficients `b_l` (each
`IsMeromorphicInCoordinatesOn (b l) univ`), a function `E` of the complex
parameter `λ ∈ X^*(P) ⊗ ℂ`, and a set `DE` of parameters, subject to two
conditions.

- *Global scalar meromorphy with a common holomorphy domain.* For every
  adelic point `g`, the scalar function `λ ↦ E(λ)(g)` is meromorphic on
  the whole parameter space in complex linear coordinates, with
  holomorphy domain `DE`
  (`IsMeromorphicInCoordinatesOn (fun λ => E λ g) DE`). Thus `DE` is
  open and dense, every evaluation is holomorphic on `DE`, and near each
  parameter some holomorphic scalar not identically zero times the
  evaluation agrees on `DE` with a holomorphic function. The set `DE` is
  the same for every `g`.
- *Agreement with the Eisenstein series.* For some `R`, for every
  parameter `λ` that is `R`-regular in the standard chamber
  (`IsStandardRegularParameter D J R λ`) and every `g`,
  `E(λ)(g) = ∑_l b_l(λ) E_P(v_l, λ)(g)`.

The first condition ties `E` on `DE` to the series on the regular
chamber: without it the values of `E` on a part of `DE` disjoint from
the chamber would be unconstrained. Individual summands
`b_l(λ) E_P(v_l, λ)` may have poles on `DE`. Let `C` be a compact set of
real coordinates `x`, for a real linear isomorphism
`e : ℝⁿ ≃ X^*(P) ⊗ ℝ`, with `i e(x) ∈ DE` for all `x ∈ C`.

The proposition asserts a threshold `c₀` such that for every truncation
parameter `T` with `c₀ < β(T)` for all simple relative roots `β`:

1. the function `(x, q) ↦ Λ^T E(i e(x))(q)`, evaluated at a
   representative of each coset, is almost everywhere strongly
   measurable for the product of Lebesgue measure restricted to `C` and
   the measure on `G(F) \ G(𝔸)¹` induced by `μ₁`;
2. there is a real `B` such that for every `x ∈ C` the truncation
   `Λ^T E(i e(x))` is square integrable on `G(F) \ G(𝔸)¹` with
   `∫ |Λ^T E(i e(x))|² ≤ B`.

The bound `B` may depend on `T`. The hypotheses and the conclusion are
those of the third conjunct of
`LocalTruncatedEisensteinFamilyUniformInnerProductStatement` (module
`AdelicTruncatedEisensteinUniformAsymptoticsStatement`), for one
standard parabolic and with the same subgroup `K` in the Eisenstein
series and in the truncation.

## Sources

Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), §2, pp. 311–312, defines the Eisenstein
series on the standard chamber and the truncation, and states the
Working hypothesis that holomorphic families of Eisenstein series are
controlled in weighted derivative norms. Arthur, *An introduction to the
trace formula* (2005), §13, Proposition 13.2 (b), pp. 70–71, bounds the
truncation of a family of functions with one finite level and uniform
weighted derivative bounds; the proposition is that estimate applied to
the family `x ↦ E(i e(x))` at a fixed truncation parameter. Bernstein
and Lapid, *On the meromorphic continuation of Eisenstein series*
(2024), Theorem 2.3 (1), p. 191, and the Corollary in §8.6, p. 226, give
the continuation with values in spaces of functions of uniform moderate
growth, which supplies the Working hypothesis. The statement for finite
holomorphic combinations and an arbitrary `K` with the two Iwasawa
conditions is derived from these results.

## Proof

`normOneTruncationStandardEisensteinFamilyL2` first obtains
`EisensteinMeromorphicContinuationStatement` in universe `0`:
`eisensteinMeromorphicContinuation_of_analyticSystem` reduces it to the
holomorphic principle of meromorphic continuation
(`meromorphicContinuationHolomorphic`) and the analytic system of the
Eisenstein series, and
`eisensteinAnalyticSystem_of_localFiniteness_of_domination` builds that
system from `uniformGrowthLocalFiniteness` and
`eisensteinSystemDomination`. The theorem
`normOneTruncationStandardEisensteinFamilyL2OfContinuation` of the
module `AdelicStandardEisensteinTruncationL2Reduction` then gives both
conclusions: it lifts the family on `C` continuously into one
fixed-level space of functions of uniform moderate growth
(`exists_compactGrowthLift_standardEisensteinFamily`), restricts it to
`G(𝔸)¹` with uniform weighted derivative bounds
(`compactGrowthFamilyNormOne`), and applies Arthur's family estimate for
the supplied `K` (`exists_isNormOneFamilyEstimate`,
`normOneTruncationFamilyUniformL2Bound`) and the quotient descent
`aestronglyMeasurable_normOneTruncation_on_compact`.

[Bernstein–Lapid journal article](https://doi.org/10.1090/jams/1020)

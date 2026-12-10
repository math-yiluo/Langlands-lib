# The functional equation for smooth torus sections on one covering

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`, `P` and
`Q` parabolic subgroups with split torus Levi data conjugate by a rational point
`w`, `K` a maximal compact subgroup in Iwasawa position for both, and `(H, χ)`,
`(H', χ')` inducing data for `P` and `Q`. Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (4), is the functional equation

\[
E(\varphi,\lambda)=E(M(w,\lambda)\varphi,\,w\lambda).
\]

For `K∞`-finite sections the Library states it on the covering as
`CoverEisensteinFunctionalEquationStatement`
(`Langlands.Covering.CentralCoverEisensteinStatements`), with `M(w, λ)φ`
expanded as `∑ coeff_i(λ) ψ_i`. Its smooth form
`CoverSmoothEisensteinFunctionalEquationFor`
(`Langlands.Covering.CentralCoverSmoothEisensteinStatements`) asserts
`E_P(φ)(λ) = E_Q(M(φ)(λ))(wλ)` for every choice of continuations: `E_P(φ)`
and `M(φ)` are continuations of `E(φ, ·)` and `M(w, ·)φ` for the one section
`φ`, with `λ` in their domains and `M(φ)(λ)` a conjugate smooth torus section;
`E_Q` is a family of continuations of `E(ψ, ·)` for all conjugate smooth torus
sections `ψ` at once, with one common domain containing `wλ`
(`coverMeromorphicContinuationValues` with the space of conjugate sections).
This module deduces the smooth form
for the smooth torus sections from the `K∞`-finite statement and the
`K∞`-finite intertwining continuation
(`CoverIntertwiningMeromorphicContinuationStatement`), given continuations with
local germs in spaces of uniform moderate growth.

## Germs

Here a family `c : X → (E → ℂ)` has local germs with domain `D` if in linear
coordinates it is locally a meromorphic family in spaces
`UniformGrowthFrechetSpace … R L` of finite level, holomorphic on `D`.

- `isMeromorphicInCoordinatesOn_observation_of_frechetGerms`: for an
  observation that is a continuous linear form on each of these spaces,
  `λ ↦ obsv(c λ)` is meromorphic in coordinates with domain `D` (by
  `hasLocalDenominators_observation_of_frechetGerms` and
  `isMeromorphicOn_of_hasLocalDenominators` of
  `Langlands.Covering.CentralCoverTorusEisensteinExtension`).
- `exists_value_of_frechetGerms`: at `λ ∈ D` the value `c λ` is the function
  of an element of such a space.
- `frechetGerms_of_isCoverMeromorphicContinuationOn`: if one continuation
  `c₁` of an operation has local germs with domain `D₁`, every continuation
  `c₂` of the same operation, with domain `D₂`, has local germs with domain
  `D₂`. Proof: the evaluations at points are continuous linear forms
  separating the points of each space; the germs of `c₁` have observations
  `c₂(λ)(y)`, holomorphic on `D₂`, on `D₁ ∩ D₂`
  (`IsCoverMeromorphicContinuationOn.eq_of_mem` of
  `Langlands.Covering.CentralCoverContinuationValueUniqueness`), so
  `Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations`
  (`Langlands.Analysis.WeakHolomorphicRemovableSingularity`) with the Taylor
  property `coverUniformGrowthTaylor` gives germs with domain `D₂`.
- `IsCoverMeromorphicContinuationOn.compactAverage_of_frechetGerms`: the compact
  right average `A_a c(λ)` of a continuation with local germs is a continuation
  of any operation that agrees with `A_a` of the original operation for
  sufficiently regular `λ`; meromorphy comes from the first item with the
  observation `u ↦ A_a u(g)` (`exists_compactAverageCLM` of
  `Langlands.Covering.CentralCoverUniformGrowthCompactObservation`).

## Expansion in independent values

- `exists_finsupp_eval_eq`: on a finite-dimensional space `T` of functions on
  `E`, every linear form is a finite linear combination of point evaluations
  (the evaluations have zero common kernel, hence span the dual).
- `exists_independent_expansion_of_continuation`: let `cont` continue a family
  `v` with domain `D` open and dense in coordinates, and suppose that `v(λ)`
  lies, for sufficiently regular `λ`, in the span of a set `S₀` with
  finite-dimensional span. Then there are finitely many `u_j ∈ S₀` and
  coefficients `coeff_j`, meromorphic in coordinates with domain `D`, with
  `v = ∑ coeff_j u_j` for sufficiently regular `λ` and `cont = ∑ coeff_j u_j`
  on `D`; the conclusion also states that the family `u` is linearly
  independent (`LinearIndependent ℂ u`). Proof: take a basis `u_j` of the span
  inside `S₀` (this is where the independence comes from, and it makes the
  coordinate forms `coeff_j` well defined); the coordinate forms are finite
  combinations of point evaluations by the
  previous lemma, so `coeff_j(λ) = ∑ c_{j,g} cont(λ)(g)` is meromorphic; the
  expansion holds in the regular region, and both sides of the expansion of
  `cont` are continuations of `v`, hence equal on `D`
  (`IsCoverMeromorphicContinuationOn.eq_of_mem`).

## Finiteness and closure

- `isInfiniteSubgroupFinite_of_mem_span`: finiteness under the preimage of a
  subgroup of `G(F∞)` (`IsInfiniteSubgroupFinite`) passes to the linear span of
  a set of such functions; the right translates of a sum lie in the sum of the
  spans of the right translates.
- `mem_of_continuousOn_of_dense`: if `v(λ)` is pointwise continuous in
  coordinates on an open region and lies in a finite-dimensional space `V` for
  `λ` in the region and in a set open and dense in coordinates, then it lies in
  `V` on the whole region, since `V` is closed in the product topology.

## Linearity

- `exists_regular_summable_parameterTwist`: for `φ` left invariant and of
  moderate growth, in a regular region the terms of the Eisenstein series
  are summable at every point (`coverEisensteinAbsoluteConvergence` of
  `Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence`).
- `exists_regular_eisensteinSeries_sum`: for finitely many such `u_j`, in one
  regular region `E(∑ c_j u_j, λ) = ∑ c_j E(u_j, λ)` for all coefficients
  `c_j`.

## Functional equation

- `coverSmoothTorus_functionalEquation`: assume
  `CoverEisensteinFunctionalEquationStatement` and
  `CoverIntertwiningMeromorphicContinuationStatement`; for every smooth torus
  section, continuations of `E(φ, λ)` and of `M(w, λ)φ` (the latter in spaces
  without left invariance), and for every smooth torus section `ψ` for
  `(H', χ')` a continuation of `E(ψ, μ)`, each with local germs; and
  continuations of `M(w, λ)` on the compact-finite torus sections with one
  common domain and values among the smooth torus sections for `(H', χ')`.
  Then `CoverSmoothEisensteinFunctionalEquationFor` holds for the smooth torus
  sections.

Proof. Let `E_P(φ)` and `M(φ)` be continuations for the section `φ` with `λ`
in their domains and `M(φ)(λ)` a smooth torus section for `(H', χ')`, and let
`E_Q` be a family of continuations of `E(ψ, ·)` for all smooth torus sections
`ψ` for `(H', χ')`, with one common domain `D_Q` containing `wλ`. Because the
domain is common to all these sections, `E_Q` can be evaluated at `wλ` both on
`M(φ)(λ)` and on each of the sections `u_j` of step 3 below.

1. By `frechetGerms_of_isCoverMeromorphicContinuationOn`, the three given
   continuations have local germs; so `E_P(φ)(λ)` and
   `E_Q(M(φ)(λ))(wλ)` are continuous (`exists_value_of_frechetGerms`). With
   `B = π⁻¹(K∞)` and its normalized Haar measure, it suffices to show that
   their averages against each isotypic weight `w_τ` agree
   (`eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq` of
   `Langlands.Covering.CentralCoverTorusEisensteinAssembly`).
2. Fix `τ` and let `φ_τ = A_τ φ`, a compact-finite torus section
   (`coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections` of
   `Langlands.Covering.CentralCoverCompactAverageSmooth`). Averaging commutes
   with the Eisenstein series and with `M(w, λ)` in a regular region
   (`exists_regular_compactAverage_eisensteinSeries`,
   `exists_regular_compactAverage_intertwiningOperator`), so `A_τ E_P(φ)` and
   `A_τ M(φ)` continue `E(φ_τ, λ)` and `M(w, λ)φ_τ`
   (`compactAverage_of_frechetGerms`).
3. The `K∞`-finite intertwining continuation expands `M(w, λ)φ_τ` in finitely
   many `K∞`-finite automorphic functions `ψ_i` for sufficiently regular `λ`.
   Let `S₀` be the set of values `M(w, λ')φ_τ` at regular `λ'` in the common
   domain of the given continuation on compact-finite sections; its span lies
   in the span of the `ψ_i`, hence is finite-dimensional, and by continuity of
   `M(w, λ)φ_τ` in `λ` (`exists_regular_compactAverage_intertwiningOperator`)
   and `mem_of_continuousOn_of_dense` it contains `M(w, λ)φ_τ` for all
   sufficiently regular `λ`. `exists_independent_expansion_of_continuation`
   gives `u_j ∈ S₀` and meromorphic `coeff_j` with
   `M(w, λ)φ_τ = ∑ coeff_j(λ) u_j` for regular `λ` and
   `A_τ M(φ)(λ) = ∑ coeff_j(λ) u_j` on the domain of `M(φ)`. Each `u_j` is a
   value of the common-domain continuation, hence a smooth torus section for
   `(H', χ')`, and `K∞`-finite as an element of the span of the `ψ_i`
   (`isInfiniteSubgroupFinite_of_mem_span`).
4. The `K∞`-finite functional equation for `φ_τ`, with the continuation
   `A_τ E_P(φ)`, the expansion `∑ coeff_j u_j` and the continuations `E_Q(u_j)`,
   gives `A_τ E_P(φ)(λ)(x) = ∑ coeff_j(λ) E_Q(u_j)(wλ)(x)`.
5. Finally, `A_τ E_Q(M(φ)(λ))` and `μ ↦ ∑ coeff_j(λ) E_Q(u_j)(μ)` both continue
   `E(A_τ M(φ)(λ), μ) = E(∑ coeff_j(λ) u_j, μ)`, by
   `compactAverage_of_frechetGerms` and by linearity of the regular Eisenstein
   series (`exists_regular_eisensteinSeries_sum`). They agree at `wλ`
   (`IsCoverMeromorphicContinuationOn.eq_of_mem`), which gives the required
   equality of averages.

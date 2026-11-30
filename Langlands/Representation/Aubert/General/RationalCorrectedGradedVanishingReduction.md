# Rational corrected graded vanishing from parabolic points and Jacquet vanishing

Module `Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingReduction`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

## Statements

`rationalCorrectedGradedVanishingStatement_of_points_and_jacquetVanishing`
proves the entire proposition
`RationalCorrectedGradedVanishingStatement.{u, v}` (module
`RationalCorrectedFiltrationTargets`) from two uniform propositions, as
hypotheses of the theorem; the binders of the target are kept unchanged:

* `GroupScheme.StandardParabolicPointsStatement.{u}`;
* `RationalSupportCategoryJacquetVanishingStatement.{u, v}` (module
  `RationalSupportCategoryTargets`).

`rationalCorrectedGradedVanishingStatement_of_jacquetVanishing` discharges
the first hypothesis with `GroupScheme.standardParabolicPointsStatement_proof`
(module `GroupScheme.Rational.StandardParabolicPointsProof`), so it derives the
target from `RationalSupportCategoryJacquetVanishingStatement.{u, v}` alone.
The module `RationalCorrectedGradedVanishingProof` applies it to
`rationalSupportCategoryJacquetVanishing`.
[Statement](RationalCorrectedFiltrationTargets.md)
[Proof of the target](RationalCorrectedGradedVanishingProof.md)

## Proof as implemented

The proof introduces every binder of the target and installs the same
instances: the affine instance from connected reductivity, the monomorphism
instance from the maximal split torus, `pointTopology`, the finite simple
roots `simpleRelativeRootFintype` and the classical decidable equality on the
Weyl quotient. Let `w` be the `n`-th length-ordered element, `J = S \ s`, and
`m` a lift of `w⁻¹`, and assume that the step changes at `n`.

1. `CorrectedFiltration.minimal_of_step_succ_ne` (module
   `CorrectedFiltrationWitnesses`) gives `IsMinimal cs J I w`: `w` is minimal
   in `W_J w W_I`.
2. **Full source intersection.** If `simpleImage cs w⁻¹ J ∩ I = I`,
   `exists_correctedLevi_of_full_intersection` (module
   `RationalCorrectedLeviCriterion`) gives `K = simpleImage cs w I ∩ J ⊆ J`,
   with `x ∈ M_I ↔ m⁻¹ x m ∈ M_K` for all `x`. It uses `hStandard` and the
   comparisons `RootLengthComparison` and `PositiveSimpleReflectionComparison`.
3. **Proper source intersection: the step cannot change.** Put
   `K = simpleImage cs w I ∩ J`.
   * `correctedTargetIntersection_supportExclusion` (module
     `RationalCorrectedLeviCriterion`) supplies the hypothesis of
     support-category Jacquet vanishing for `K`: `K` has fewer elements than
     `I`, and a root association preserves the number of simple roots. The
     Jacquet vanishing hypothesis then makes the actual `r_K(E)` a
     subsingleton, so every vector of `E` is a `U_K`-relation
     (`Jacquet.Localization.mk_eq_zero`).
   * `pointSourceIntersectionIdentities` (module
     `RationalPointSourceGeometry`), applied at `w⁻¹` with minimality
     `isMinimal_inv cs hw`, the lift `m` and, after `inv_inv`, the index
     `simpleImage cs w I ∩ J`, gives in its third clause
     `M_J ∩ m⁻¹ U_I m = M_J ∩ U_K`. Hence `m x m⁻¹ ∈ U_I` for
     `x ∈ M_J ∩ U_K`.
   * `projection_mem_conjugate_parabolic` (module
     `RationalGeometricStabilizerProjection`) shows that the Levi projection of
     `P_I` preserves `P_I ∩ m P_J m⁻¹`.
   * `standardParabolic_monotone` and `standardUnipotent_antitone` (module
     `RationalStandardComplex`), with `GroupScheme.standardParabolicOrder`, give
     `U_K ≤ P_K ≤ P_J` and `U_J ≤ U_K`.
   * `CorrectedFiltration.inducingCoefficient_mem_ker` (module
     `CorrectedOrbitVanishing`) then shows that the coefficient `E_{U_J}` of
     the orbit piece has zero coinvariants under
     `{p ∈ P_J : m p m⁻¹ ∈ U_I}`.
   * `CorrectedFiltration.orbitCompactInduced_mem_relations` (same module)
     shows that the orbit piece has zero `U_I`-coinvariants. It uses
     `continuous_standard_projection`, `isClosed_standard_parabolic`, and the
     limit-of-compact-subgroups property of `U_I ∩ P_I`
     (`isLimitOfCompactSubgroups_subgroupOf`, from
     `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`).
   * `CorrectedFiltration.step_succ_eq_of_orbitPiece_mem_relations` (same
     module) concludes `step (n + 1) = step n`, contradicting the assumption.
     Its inputs are:
     * `SurvivingSupportHypotheses`, from
       `rationalCorrectedSurvivingSupportStatement_of_prerequisites` (module
       `RationalCorrectedSupportAssembly`) applied to the points hypothesis and
       `BruhatTits.dynamicParabolicQuotientCompact`: the group supports of
       the consecutive modified supports are open, the larger one is left
       `P_J`-invariant, and their difference is the single double coset
       `P_J m⁻¹ P_I`;
     * unimodularity, from
       `standardUnipotent_isUnimodular_of_standardCocharacterStatement`;
     * compactness of `P_J \ G`, from `compactSpace_leftQuotient_parabolic`
       and `BruhatTits.dynamicParabolicQuotientCompact`;
     * closedness of every `P_J`, from `isClosed_standard_parabolic`;
     * σ-compactness, from `reductiveRationalPoint_secondCountable`.

The decidable-equality instances that different modules use for
`Finset.inter` are reconciled by extensionality. The statement is unaffected.

## Scope

Both theorems keep all of the target's binders, characteristics, splitness
cases, empty simple-root sets and the representation universe
`max (u + 1) v`. They add no finite-length, admissibility, compactness,
endpoint or compact-limit premise. Compactness, compact limits, the
parabolic order and unimodularity all come from the proved theorems named
above and the displayed `hStandard`. The module uses no Langlands
classification, character independence or adjointness result of its own.
Its geometric input is the single-orbit analysis of the modules
`CorrectedOrbitVanishing` and `SplitKernelCoinvariantVanishing`, together with
the orbit restriction `CorrectedFiltration.stepRestriction` of the module
`CorrectedGradedReduction`.

## Provenance

The declarations are internal. The route is that of the corrected proof of
Aubert's Theorem 3.6 in the erratum (Trans. Amer. Math. Soc. 348 (1996),
pp. 4688–4689), with the double-coset correction of Ban–Jantzen (2016),
Section 4, pp. 160–162.

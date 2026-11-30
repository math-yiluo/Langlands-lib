import Langlands.Representation.Aubert.General.CorrectedOrbitVanishing
import Langlands.Representation.Aubert.General.CorrectedFiltrationWitnesses
import Langlands.Representation.Aubert.General.RationalCorrectedFiltrationTargets
import Langlands.Representation.Aubert.General.RationalCorrectedSupportAssembly
import Langlands.Representation.Aubert.General.RationalCorrectedLeviCriterion
import Langlands.Representation.Aubert.General.RationalPointSourceGeometry
import Langlands.Representation.Aubert.General.RationalGeometricStabilizerProjection
import Langlands.Representation.Aubert.General.RationalUnipotentRegularity
import Langlands.Representation.Aubert.General.RationalSupportCategoryTargets
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.Aubert.General.RationalStandardParabolicTransport
import Langlands.BruhatTits.Parabolic.QuotientCompactProof
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Rational.StandardParabolicPointsProof

/-! # Rational corrected graded vanishing from parabolic points and Jacquet vanishing

`rationalCorrectedGradedVanishingStatement_of_points_and_jacquetVanishing`
proves the exact `RationalCorrectedGradedVanishingStatement` from the two
named propositions `StandardParabolicPointsStatement` and
`RationalSupportCategoryJacquetVanishingStatement`. A change of the step at the
`i`-th length-ordered element `w` forces `w` to be minimal in `W_J w W_I`. If
the source intersection `simpleImage w⁻¹ J ∩ I` is all of `I`, the published
Levi criterion gives the required `K`. Otherwise the Jacquet module of `E`
along `K = simpleImage w I ∩ J` vanishes, the coefficients of the new orbit
piece have zero coinvariants, the orbit piece has zero `U_I`-coinvariants, and
the step does not change, a contradiction.

`rationalCorrectedGradedVanishingStatement_of_jacquetVanishing` discharges the
first proposition with `standardParabolicPointsStatement_proof`.
-/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Group.RelativeWeylIndexing

/-- The exact rational corrected graded vanishing statement follows from the
standard parabolic points statement and support-category Jacquet vanishing. -/
theorem rationalCorrectedGradedVanishingStatement_of_points_and_jacquetVanishing
    (hPoints : StandardParabolicPointsStatement.{u})
    (hvan : RationalSupportCategoryJacquetVanishingStatement.{u, v}) :
    RationalCorrectedGradedVanishingStatement.{u, v} := by
  intro k _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro _ _ _ ν hν hStandard hInter hRoots hN hZ hU hM
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  intro _ _
  let : DecidableEq (Weyl i) := Classical.decEq _
  intro CM cs hLength hSimple hLevi I E hE s n hn hne m hm
  have hw := CorrectedFiltration.minimal_of_step_succ_ne E I s n hn hne
  set w := Support.rankOrderedElement cs.length n hn with hwdef
  set J := Finset.univ \ s with hJdef
  by_cases hfull : simpleImage cs w⁻¹ J ∩ I = I
  · exact exists_correctedLevi_of_full_intersection i ν hN hZ cs hLength hSimple hG hi hν
      hStandard I J w hw hfull m hm
  exfalso
  apply hne
  set K := simpleImage cs w I ∩ J with hKdef
  let dec := isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν
  have hOrder : StandardParabolicOrderStatement.{u} := standardParabolicOrder
  have hUc : ∀ I, Jacquet.Localization.IsLimitOfCompactSubgroups (unipotent i ν I) := fun I =>
    standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
      i ν hStandard hG hi hν I
  have : SecondCountableTopology (RationalPoint k G.X) :=
    reductiveRationalPoint_secondCountable k G hG
  have : SigmaCompactSpace (RationalPoint k G.X) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : ∀ J, CompactSpace (Induction.LeftQuotient (parabolic i ν J)) := fun J =>
    compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
      hStandard hG hi hν J
  have hPc : ∀ J, IsClosed (parabolic i ν J : Set (RationalPoint k G.X)) := fun J =>
    isClosed_standard_parabolic i ν hStandard hG hi hν J
  have hδ : ∀ J, IsUnimodularModulus (unipotent i ν J) (hU J) := fun J =>
    standardUnipotent_isUnimodular_of_standardCocharacterStatement i ν hStandard hG hi hν J
      (hU J)
  have hsupp := rationalCorrectedSurvivingSupportStatement_of_prerequisites
    ⟨hPoints, BruhatTits.dynamicParabolicQuotientCompact⟩ k G hG T i hi ν hν hStandard hOrder
    hInter hRoots hN hZ hU hM hUc CM cs hLength hSimple hLevi
  have H := hsupp I s n hn m hm hw
  have hKJ : K ⊆ J := Finset.inter_subset_right
  have hEK : Subsingleton ((jacquetFunctor.{u, max (u + 1) v} (dec K) (hU K)).obj E) :=
    hvan k G hG T i hi ν hν hStandard hInter hRoots hN hZ hU hM I K (by
      intro J' n' hJ'
      apply correctedTargetIntersection_supportExclusion i ν hN hZ cs I J w hfull J' n'
      intro a ha
      have haK := hJ' ha
      simpa only [hKdef, Finset.mem_inter] using haK) E hE
  have hrelK : ∀ e : E, e ∈ Jacquet.Localization.relations E.representation
      (unipotent i ν K) 1 := by
    intro e
    rw [← Jacquet.Localization.mk_eq_zero]
    exact @Subsingleton.elim _ hEK _ _
  have hsrc := (pointSourceIntersectionIdentities i ν hN hZ cs hStandard hG hi hν hInter
    hLength hSimple I J w⁻¹ (isMinimal_inv cs hw) m hm).2.2
  rw [inv_inv] at hsrc
  have hMU : ∀ x ∈ levi i ν J, x ∈ unipotent i ν K →
      (m : RationalPoint k G.X) * x * (m : RationalPoint k G.X)⁻¹ ∈ unipotent i ν I := by
    intro x hxJ hxK
    have hx : (⟨x, hxJ⟩ : levi i ν J) ∈ (geometricSourceIntersection (unipotent i ν I)
        (levi i ν J) (m : RationalPoint k G.X)).subgroupOf (levi i ν J) := by
      rw [hsrc, Subgroup.mem_subgroupOf]
      convert hxK using 2
      ext a
      simp only [hKdef, Finset.mem_inter]
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (Subgroup.mem_inf.mp hx).2
    have hyx' : (m : RationalPoint k G.X)⁻¹ * y * (m : RationalPoint k G.X)⁻¹⁻¹ = x := hyx
    have he : (m : RationalPoint k G.X) * x * (m : RationalPoint k G.X)⁻¹ = y := by
      rw [← hyx']
      group
    rw [he]
    exact hy
  have hproj : ∀ q : parabolic i ν I,
      (m : RationalPoint k G.X)⁻¹ * (q : RationalPoint k G.X) * m ∈ parabolic i ν J →
        (m : RationalPoint k G.X)⁻¹ * (((dec I).projection q : levi i ν I) :
          RationalPoint k G.X) * m ∈ parabolic i ν J := by
    intro q hq
    have hq' : (q : RationalPoint k G.X) ∈
        (parabolic i ν J).map (MulAut.conj (m : RationalPoint k G.X)).toMonoidHom := by
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      exact hq
    have h := projection_mem_conjugate_parabolic i ν hStandard hG hi hν hN I J (dec I) m q hq'
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h
    exact h
  have hUKJ : unipotent i ν K ≤ parabolic i ν J :=
    (dec K).unipotent_le.trans (standardParabolic_monotone i ν hOrder hG hi hν hKJ)
  have hUJK : unipotent i ν J ≤ unipotent i ν K :=
    standardUnipotent_antitone i ν hOrder hG hi hν hKJ
  refine CorrectedFiltration.step_succ_eq_of_orbitPiece_mem_relations.{u, u, max (u + 1) v}
    (parabolic i ν)
    (levi i ν) (unipotent i ν) dec hU hδ (torusPoints i) cs hPc H E ?_
  intro φ
  exact CorrectedFiltration.orbitCompactInduced_mem_relations (dec I)
    (continuous_standard_projection i ν hStandard hG hi hν I) (hPc J) (hPc I) (hU I)
    (m : RationalPoint k G.X) hproj
    (isLimitOfCompactSubgroups_subgroupOf (unipotent i ν I) (parabolic i ν I) (hPc I) (hUc I))
    _ (CorrectedFiltration.inducingObject.{u, u, max (u + 1) v} (parabolic i ν) (levi i ν)
      (unipotent i ν) dec E J).property
    (CorrectedFiltration.inducingCoefficient_mem_ker (dec J) E.representation
      (m : RationalPoint k G.X) hUKJ hUJK hMU hrelK) φ

/-- The exact rational corrected graded vanishing statement follows from
support-category Jacquet vanishing alone, using the proof
`standardParabolicPointsStatement_proof` of the standard parabolic points
statement. -/
theorem rationalCorrectedGradedVanishingStatement_of_jacquetVanishing
    (hvan : RationalSupportCategoryJacquetVanishingStatement.{u, v}) :
    RationalCorrectedGradedVanishingStatement.{u, v} :=
  rationalCorrectedGradedVanishingStatement_of_points_and_jacquetVanishing
    standardParabolicPointsStatement_proof hvan

end Langlands.Aubert.General.RationalPointFamily

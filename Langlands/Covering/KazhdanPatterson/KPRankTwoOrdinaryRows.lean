import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
import Langlands.Covering.KazhdanPatterson.KPRankTwoCutoffRows
import Langlands.Covering.KazhdanPatterson.KPLinearCutoffLimit
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Filter
open scoped _root_.Topology

namespace RankTwoMoments

open scoped _root_.InnerProductSpace

section Split

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  (P : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace P]
  {A C : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {k m : X → Lp ℂ 2 ν}
  {D : Set X}

private theorem cutoff_sandwich (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (ht : IsTraceClass T)
    (hD : MeasurableSet D) :
    let χ := quotientL2Indicator (ν := ν) hD
    operatorTrace (χ ∘L T ∘L χ) = operatorTrace (χ ∘L T) := by
  let χ := quotientL2Indicator (ν := ν) hD
  have h := (operatorTraceCyclicity _ _ T χ χ ht).2.2
  have h' := (operatorTraceCyclicity _ _ T χ (ContinuousLinearMap.id ℂ _) ht).2.2
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h'
  rw [ContinuousLinearMap.comp_assoc, show χ ∘L χ = χ from cutoff_idempotent hD, ← h'] at h
  exact h

private theorem restricted_row_op
    (hA : Commute P.starProjection A) (hC : Commute P.starProjection C.adjoint) :
    let B := P.orthogonalProjectionOnto ∘L (A ∘L C.adjoint) ∘L P.subtypeL
    (A ∘L P.subtypeL) ∘L (C ∘L P.subtypeL).adjoint =
      (P.subtypeL ∘L B) ∘L P.orthogonalProjectionOnto := by
  rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL]
  change A * P.starProjection * C.adjoint = P.starProjection * (A * C.adjoint) * P.starProjection
  have hp : P.starProjection * P.starProjection = P.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact P.starProjection_mem_subspace_eq_self (P.orthogonalProjectionOnto x)
  rw [← mul_assoc, hA.eq, mul_assoc (A * _), ← hC.eq, ← mul_assoc, mul_assoc A P.starProjection P.starProjection, hp]

/-- Split the integrated diagonal before passing to a limit. The second
integral pairs the orthogonal-complement projections of the actual rows. -/
theorem cutoff_rows_split [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (ha : HasCutoffRows A k D) (hc : HasCutoffRows C m D) (hD : MeasurableSet D)
    (hA : Commute P.starProjection A) (hC : Commute P.starProjection C.adjoint)
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L (A ∘L C.adjoint) ∘L P.subtypeL)) :
    (∫ x in D, inner ℂ (k x) (m x) ∂ν) =
      subspaceCutoffTrace P (P.orthogonalProjectionOnto ∘L (A ∘L C.adjoint) ∘L P.subtypeL) hD +
      ∫ x in D, inner ℂ (Pᗮ.orthogonalProjectionOnto (k x)) (Pᗮ.orthogonalProjectionOnto (m x)) ∂ν := by
  let B := P.orthogonalProjectionOnto ∘L (A ∘L C.adjoint) ∘L P.subtypeL
  let T := (P.subtypeL ∘L B) ∘L P.orthogonalProjectionOnto
  have ht' : IsTraceClass T := isTraceClass_sandwich B _ _ ht
  obtain ⟨_, hi, he⟩ := (ha.submodule P).trace (hc.submodule P) hD
  have hj := ((ha.submodule Pᗮ).trace (hc.submodule Pᗮ) hD).2.1
  have htrow : (A ∘L P.subtypeL) ∘L (C ∘L P.subtypeL).adjoint = T := restricted_row_op P hA hC
  rw [← ContinuousLinearMap.comp_assoc (A ∘L P.subtypeL), htrow, cutoff_sandwich T ht' hD] at he
  unfold subspaceCutoffTrace
  rw [he]
  erw [← integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [← inner_add_right, ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
      Submodule.starProjection_add_starProjection_orthogonal]

/-- The diagonal contribution of the orthogonal complement of a closed subspace. -/
def continuousDiagonal (k m : X → Lp ℂ 2 ν) (D : Set X) : ℂ :=
  ∫ x in D, inner ℂ (Pᗮ.orthogonalProjectionOnto (k x)) (Pᗮ.orthogonalProjectionOnto (m x)) ∂ν

end Split

variable {K : Type} [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1+1))
local notation "H" => CanonicalL2 K 1
local notation "Y" => CanonicalQuotient K GLG
local notation "Disc" => discreteSpectrum K GLG hGL

private theorem cutoff_eq (B : H →L[ℂ] H) {D : Set Y} (hD : MeasurableSet D) :
    ordinaryCutoffTrace (K := K) B hD = subspaceCutoffTrace Disc
      ((Disc).orthogonalProjectionOnto ∘L B ∘L (Disc).subtypeL) hD := by
  unfold ordinaryCutoffTrace ordinaryDiscrete
  norm_num only

theorem ordinaryCutoffTrace_split [TopologicalSpace.SeparableSpace H] {A C : H →L[ℂ] H} {k m : Y → H} {D : Set Y}
    (ha : HasCutoffRows A k D) (hc : HasCutoffRows C m D) (hD : MeasurableSet D)
    (hA : Commute (Disc).starProjection A) (hC : Commute (Disc).starProjection C.adjoint)
    (ht : IsTraceClass (ordinaryDiscrete (K := K) (A ∘L C.adjoint))) :
    (∫ x in D, inner ℂ (k x) (m x) ∂canonicalMeasure K GLG) =
      ordinaryCutoffTrace (K := K) (A ∘L C.adjoint) hD + continuousDiagonal Disc k m D := by
  rw [cutoff_eq]
  exact cutoff_rows_split Disc ha hc hD hA hC ((tcDisc (K := K) _).mp ht)

end RankTwoMoments
end Langlands.KazhdanPatterson

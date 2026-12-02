import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixInvolutivityProof
import Langlands.Representation.Aubert.LocalFieldSegmentExchangeStatement
import Langlands.Representation.Aubert.LocalFieldSegmentExchangeJacquetClass
import Langlands.Representation.Aubert.LocalFieldSegmentGrothendieck
import Langlands.Representation.Aubert.LocalFieldSegmentJacquetClassDetection
import Langlands.Representation.Aubert.LocalFieldMatrixAubertClassSupport
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof

/-! The exact endpoint exchange follows from full Jacquet detection. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace Langlands.Aubert.LocalFieldGraded

open _root_.CategoryTheory GeneralLinear Geometric SmoothRep VirtualRepresentation
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.IrreducibleOperator
open SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification (SegmentFullJacquetStatement)
open CuspidalSupport (IsLeviQuasicuspidal)
open General.RationalPointFamily.GL

universe u v

private theorem signedSegmentExchange {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (hFull : SegmentFullJacquetStatement.{u,max (u + 1) v} K T)
    (Δ : Segment.{max (u + 1) v,u} T)
    (h : LocalFieldMatrixParabolicExactLength.{u,v} T Δ.degree)
    (πZ πS : letI := T.topology;
      SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear Δ.degree K.Carrier))
    (hZ : T.IsSegmentSocle Δ πZ) (hS : T.IsSegmentHead Δ πS)
    (hZL : letI := T.topology; πZ.HasFiniteLength) (hSL : letI := T.topology; πS.HasFiniteLength) :
    letI := T.topology
    localFieldMatrixAlternatingOperator T Δ.degree h (ofRepresentation πZ hZL) =
      (-1 : ℤ) ^ (Δ.degree - Δ.length) • ofRepresentation πS hSL := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let D := localFieldMatrixAlternatingOperator T Δ.degree h
  let j := map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
  let z := ofRepresentation πZ hZL
  let s := ofRepresentation πS hSL
  let ε : ℤ := (-1) ^ (Δ.degree - Δ.length)
  have hJ : j (D z) = j (ε • s) := by
    change (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2) (D z) =
      (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2) (ε • s)
    rw [localFieldJacquetClassModels_eq.{u,max (u + 1) v} T B (h B).2.2.1 (h B).2.2.2]
    exact segmentJacquet_signedAubert.{u,v} T hFull Δ h πZ πS hZ hS hZL hSL
  obtain ⟨A, hA, hiZ, jZ, hjZ, -⟩ := hZ
  let σ := FiniteTensor.externalSmoothObject (fun i : Fin B.length => (T.segmentFactor Δ A i).obj)
  let P := (T.normalizedParabolicInductionFunctor B).obj σ
  have hσ := AllFieldBZ.CuspidalSupport.glCuspidalTensor K T Δ.degree Δ.degree_pos B
    (T.segmentFactor Δ A)
  let hσL := hasFiniteLength_of_isIrreducible hσ.1
  let hP := (h B).1 σ hσL
  have hsubZ : IsSubquotient πZ P :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom jZ, hjZ⟩
  obtain ⟨A', hA', hHead⟩ := hS
  let e := SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA)
  obtain ⟨hiS, q, hq, -⟩ := hHead.of_equiv e
  have hsubS : IsSubquotient πS P :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩
  have hzSup : (factorMap (D z)).support ⊆ (compositionFactors ⟨P,hP⟩).support :=
    factorMap_matrixAubert_support.{u,v} T Δ.degree_pos h B σ hσL hσ.2.2 πZ hZL hsubZ
  have hsSup : (factorMap (ε • s)).support ⊆ (compositionFactors ⟨P,hP⟩).support := by
    rw [map_smul]
    exact Finsupp.support_smul.trans
      (factorMap_support_subset πS P hSL hP (fun X _ hx =>
        smoothSubquotientTransitivity ℂ _ _ _ X hx hsubS))
  exact exactClasses_eq_of_detectedDifference.{u,v} T
    (localFieldSegmentJacquetDetection.{u,max (u + 1) v} T) Δ A hA h hP (D z) (ε • s) hzSup hsSup hJ

private theorem segmentExchange {K : LocalFieldPackage.{u}} (T : K.TopologicalData) :
    letI := T.topology
    ∀ (Δ : Segment.{max (u + 1) v,u} T)
      (πZ πS : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear Δ.degree K.Carrier)),
      T.IsSegmentSocle Δ πZ → T.IsSegmentHead Δ πS →
      ∀ (hZ : πZ.HasFiniteLength) (hS : πS.HasFiniteLength)
        (h : LocalFieldMatrixParabolicExactLength.{u,v} T Δ.degree),
      let z := ofRepresentation πZ hZ
      let s := ofRepresentation πS hS
      let ε : ℤ := (-1) ^ (Δ.degree - Δ.length)
      let D := localFieldMatrixAlternatingOperator T Δ.degree h
      let I := adjustOperator.{u,max (u + 1) v} T Δ.degree D
      D z = ε • s ∧ D s = ε • z ∧ I z = s ∧ I s = z := by
  let := T.topology
  intro Δ πZ πS hZ hS hZL hSL h z s ε D I
  have hDz : D z = ε • s :=
    signedSegmentExchange.{u,v} T
      (AllFieldBZ.Classification.segmentFullJacquet.{u,max (u + 1) v} K T)
      Δ h πZ πS hZ hS hZL hSL
  obtain ⟨_, hSquare⟩ := localFieldMatrixInvolutivity.{u,v} K.Carrier T Δ.degree
  have hε : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow]
    norm_num
  have hDs : D s = ε • z := calc
    _ = ε • (ε • D s) := by rw [smul_smul, hε, one_smul]
    _ = ε • D (ε • s) := congrArg (ε • ·) (D.map_smul ε s).symm
    _ = ε • z := by
      rw [← hDz]
      exact congrArg (ε • ·) (LinearMap.congr_fun hSquare z)
  have hZi : πZ.IsIrreducible := by
    obtain ⟨_, _, hs⟩ := hZ
    exact hs.1
  have hSi : πS.IsIrreducible := by
    obtain ⟨_, _, hs⟩ := hS
    exact hs.1
  have hIZ : I z = ε • D z :=
    (adjustOperator_irreducible.{u,max (u + 1) v} T Δ.degree D πZ hZi hZL).trans
      (congrArg (· • D z) (supportSign_of_segmentSupport.{u,max (u + 1) v} T Δ πZ hZi
        (segmentSocle_hasSupport.{u,max (u + 1) v} T Δ πZ hZ)))
  have hIS : I s = ε • D s :=
    (adjustOperator_irreducible.{u,max (u + 1) v} T Δ.degree D πS hSi hSL).trans
      (congrArg (· • D s) (supportSign_of_segmentSupport.{u,max (u + 1) v} T Δ πS hSi
        (segmentSpecial_hasSupport.{u,max (u + 1) v} T Δ πS hS)))
  exact ⟨hDz, hDs, by rw [hIZ, hDz, smul_smul, hε, one_smul],
    by rw [hIS, hDs, smul_smul, hε, one_smul]⟩

/-- The signed and support-adjusted exchange of both actual segment endpoints. -/
theorem localFieldSegmentExchange : LocalFieldSegmentExchangeStatement.{u,v} := by
  intro F _ T
  exact segmentExchange.{u,v} (K := LocalFieldPackage.ofField F) T

end Langlands.Aubert.LocalFieldGraded

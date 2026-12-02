import Langlands.Representation.Aubert.LocalFieldSegmentJacquetDetectionProof
import Langlands.Representation.Aubert.General.LocalFieldGLRationalOperatorStatement

/-! Equality of exact classes detected by full segment Jacquet restriction. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace Langlands.Aubert.LocalFieldGraded

open _root_.CategoryTheory GeneralLinear Geometric SmoothRep VirtualRepresentation
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.IrreducibleOperator
open SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open CuspidalSupport (IsLeviQuasicuspidal)
open General.RationalPointFamily.GL

universe u v

theorem exactClasses_eq_of_detectedDifference {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (hDetect : LocalFieldSegmentJacquetDetectionStatement.{u,max (u + 1) v}
      (F := K) T)
    (Δ : Segment.{max (u + 1) v,u} T)
    (A : letI := T.topology;
      SupercuspidalRep.{u,max (u + 1) v} (F := K.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A)
    (h : LocalFieldMatrixParabolicExactLength.{u,v} T Δ.degree) :
    letI := T.topology
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let σ := FiniteTensor.externalSmoothObject (fun i : Fin B.length => (T.segmentFactor Δ A i).obj)
    let P := (T.normalizedParabolicInductionFunctor B).obj σ
    ∀ (hP : P.HasFiniteLength)
      (x y : SmoothRep.FiniteLengthGrothendieckGroup.{0,u,max (u + 1) v}
        ℂ (GeneralLinear Δ.degree K.Carrier)),
      (factorMap x).support ⊆ (compositionFactors ⟨P,hP⟩).support →
      (factorMap y).support ⊆ (compositionFactors ⟨P,hP⟩).support →
      let j := map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
      j x = j y → x = y := by
  let := T.topology
  classical
  intro B σ P hP x y hx hy j hj
  let w := factorMap (x - y)
  have hw : w.support ⊆ (compositionFactors ⟨P,hP⟩).support := by
    change (factorMap (x - y)).support ⊆ _
    rw [map_sub]
    exact Finsupp.support_sub.trans (Finset.union_subset hx hy)
  let J := jacquetOnFactors.{u,max (u + 1) v} T B (h B).2.2.1 (h B).2.2.2
  have hJ : J w = 0 := by
    rw [show J w = factorMap (j (x - y)) from
      jacquetOnFactors_factorMap.{u,max (u + 1) v} T B _ _ _,
      map_sub, hj, sub_self, map_zero]
  have hpos : w ∈ effective :=
    hDetect Δ A hA hP (h B).2.2.1 (h B).2.2.2 w hw (by
      change J w ∈ effective
      rw [hJ]
      exact effective.zero_mem)
  have hneg : -w ∈ effective :=
    hDetect Δ A hA hP (h B).2.2.1 (h B).2.2.2 (-w)
      (by simpa only [Finsupp.support_neg] using hw) (by
        change J (-w) ∈ effective
        rw [map_neg, hJ, neg_zero]
        exact effective.zero_mem)
  have hw0 : w = 0 := by
    ext c
    have h₁ : 0 ≤ w c := hpos c
    have h₂ : 0 ≤ -w c := by simpa only [Finsupp.neg_apply] using hneg c
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  have hf := congrArg (realizeIrreducibles ℂ (GeneralLinear Δ.degree K.Carrier)) hw0
  change realizeIrreducibles ℂ (GeneralLinear Δ.degree K.Carrier) (factorMap (x - y)) = _ at hf
  rw [show realizeIrreducibles ℂ (GeneralLinear Δ.degree K.Carrier) (factorMap (x - y)) = x - y
    from LinearMap.congr_fun realize_comp_factorMap (x - y), map_zero] at hf
  exact sub_eq_zero.mp hf

end Langlands.Aubert.LocalFieldGraded

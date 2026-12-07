import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry
import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction

/-! Ordered induction in stages for consecutive segments. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "C₀" => segmentBlockShape n k
local notation "B₀" => segmentShape n k
local notation "S₀" => segmentRefinement n k

/-- Induce each segment internally at the supplied offsets. -/
def segmentInnerBlocks (a : ∀ i, Fin (k i + 1) → ℂ) :
    Blocks.{uF,max uF uV} T C₀ :=
  fun i => induced T (S₀ i) (fun _ => π i) (a i)

/-- Flatten the offsets with one common shift in each segment. -/
def segmentParametersWithOffsets (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    Fin (∑ i, (k i + 1)) → ℂ :=
  fun j => let v := (segmentPosition k).symm j; a v.1 v.2 + t v.1

def segmentOccurrenceEquiv {q q' : Σ i, Fin (k i + 1)} (h : q = q') :
    letI := T.topology
    (π q.1 : Type (max uF uV)) ≃ₗ[ℂ] (π q'.1 : Type (max uF uV)) := by
  let := T.topology
  cases h
  exact LinearEquiv.refl ℂ _

theorem segmentOccurrenceEquiv_heq {q q' : Σ i, Fin (k i + 1)} (h : q = q')
    (v : π q.1) :
    HEq (segmentOccurrenceEquiv T n k π h v) v := by
  cases h
  rfl

/-- Regroup the fine tensor along the ordered segments, keeping the actual
carrier of each occurrence. This comparison is independent of the twists. -/
def segmentTensorRegroup :
    BlockTensor T B₀ (segmentBlocks T k π) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => BlockTensor T (S₀ i) (fun _ => π i)) :=
  let e := segmentPosition k
  (FiniteTensor.regroupLinearEquiv ℂ (fun j => (segmentBlocks T k π j : Type (max uF uV))) e).trans
    (PiTensorProduct.congr (fun i => PiTensorProduct.congr (fun j =>
      segmentOccurrenceEquiv T n k π (e.symm_apply_apply ⟨i, j⟩))))

theorem segmentTensorRegroup_tprod
    (v : ∀ j, (segmentBlocks T k π j : Type (max uF uV))) :
    segmentTensorRegroup T n k π (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (fun j =>
        segmentOccurrenceEquiv T n k π ((segmentPosition k).symm_apply_apply ⟨i, j⟩)
          (v (segmentPosition k ⟨i, j⟩)))) := by
  unfold segmentTensorRegroup
  rw [LinearEquiv.trans_apply, FiniteTensor.regroupLinearEquiv_tprod]
  let e := segmentPosition k
  let c (i : Fin m) := PiTensorProduct.congr (R := ℂ) (fun j =>
    segmentOccurrenceEquiv T n k π (e.symm_apply_apply ⟨i, j⟩))
  exact (PiTensorProduct.congr_tprod c
    (fun i => PiTensorProduct.tprod ℂ (fun j => v (e ⟨i, j⟩)))).trans
      (congrArg (PiTensorProduct.tprod ℂ) (funext fun i => PiTensorProduct.congr_tprod _ _))

private theorem segmentOccurrenceEquiv_action (b : ∀ i, Fin (k i + 1) → ℂ)
    {q q' : Σ i, Fin (k i + 1)} (h : q = q')
    (g : GeneralLinear (n q'.1 + 1) F.Carrier) :
    letI := T.topology
    ∀ v : π q.1,
      segmentOccurrenceEquiv T n k π h
          ((twistedBlocks T (S₀ q.1) (fun _ => π q.1) (b q.1) q.2).representation
            (reindex (R := F.Carrier)
              (finCongr (congrArg (fun z : Σ i, Fin (k i + 1) => n z.1 + 1) h.symm)) g) v) =
        (twistedBlocks T (S₀ q'.1) (fun _ => π q'.1) (b q'.1) q'.2).representation g
          (segmentOccurrenceEquiv T n k π h v) := by
  cases h
  intro v
  have hg : reindex (R := F.Carrier) (finCongr (rfl : n q.1 + 1 = n q.1 + 1)) g = g := by
    ext i j
    rfl
  rw [hg]
  rfl

set_option maxHeartbeats 2000000 in
/-- Regroup the fine inducing representation as the tensor of the local
shifted inducing representations over the refined Levi. -/
def segmentInducingEquiv (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    let e := segmentPosition k
    let ξ := twistedBlocks T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a t)
    let A := fun i => FiniteTensor.externalSmoothObject
      (twistedBlocks T (S₀ i) (fun _ => π i) (fun j => a i j + t i))
    Representation.Equiv
      (((B₀).blockTensor (fun j => (ξ j).representation)).comp
        ((B₀).leviRefinementEquiv C₀ S₀ e (segmentStageRank n k) F.Carrier).symm.toMonoidHom)
      (RefinedInductionTensor.inducingRepresentation F T C₀ S₀ A) := by
  let := T.topology
  intro e ξ A
  refine Representation.Equiv.mk (segmentTensorRegroup T n k π) ?_
  intro l
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change segmentTensorRegroup T n k π
      (FiniteTensor.external (fun j => (ξ j).representation)
        (((B₀).leviRefinementEquiv C₀ S₀ e (segmentStageRank n k) F.Carrier).symm l)
          (PiTensorProduct.tprod ℂ v)) =
    FiniteTensor.external (fun i => (A i).representation)
      ((refinedLeviEquiv F.Carrier C₀ S₀).symm l)
        (segmentTensorRegroup T n k π (PiTensorProduct.tprod ℂ v))
  rw [FiniteTensor.external_tprod, segmentTensorRegroup_tprod T n k π v]
  erw [segmentTensorRegroup_tprod T n k π, FiniteTensor.external_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun i => ?_)
  change PiTensorProduct.tprod ℂ _ =
    FiniteTensor.external (fun j =>
      (twistedBlocks T (S₀ i) (fun _ => π i) (fun j => a i j + t i) j).representation) _
      (PiTensorProduct.tprod ℂ _)
  rw [FiniteTensor.external_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun j => ?_)
  rw [show ((B₀).leviRefinementEquiv C₀ S₀ e (segmentStageRank n k) F.Carrier).symm l (e ⟨i, j⟩) =
      reindex (R := F.Carrier) (finCongr (segmentStageRank n k ⟨i, j⟩))
        ((refinedLeviEquiv F.Carrier C₀ S₀).symm l i j) from
    (B₀).nestedLeviEquiv_symm_apply C₀ S₀ e (segmentStageRank n k) F.Carrier _ i j]
  exact segmentOccurrenceEquiv_action T n k π (fun i j => a i j + t i)
    (e.symm_apply_apply ⟨i, j⟩) _ (v (e ⟨i, j⟩))

private def segmentBlockEvaluation (i : Fin m) (b : Fin (k i + 1) → ℂ) :
    (induced T (S₀ i) (fun _ => π i) b : Type (max uF uV)) →ₗ[ℂ]
      BlockTensor T (S₀ i) (fun _ => π i) :=
  let := T.topology
  let := T.generalLinearTopologicalGroup ((C₀).size i)
  Induction.FiniteProductTensorBijective.evalLinear ((S₀ i).parabolic F.Carrier) _ 1

/-- Evaluate the centered inner functions at one and flatten their tensor. -/
def segmentTensorEvaluation (a : ∀ i, Fin (k i + 1) → ℂ) :
    BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ]
      BlockTensor T B₀ (segmentBlocks T k π) :=
  (segmentTensorRegroup T n k π).symm.toLinearMap.comp
    (PiTensorProduct.map (fun i => segmentBlockEvaluation T n k π i (a i)))

set_option backward.isDefEq.respectTransparency.types true in
theorem segmentTensorEvaluation_tprod (a : ∀ i, Fin (k i + 1) → ℂ)
    (f : ∀ i : Fin m, segmentInnerBlocks T n k π a i) :
    segmentTensorEvaluation T n k π a (PiTensorProduct.tprod ℂ f) =
      (segmentTensorRegroup T n k π).symm
        (PiTensorProduct.tprod ℂ (fun i =>
          inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (f i) 1)) := by
  let e (i : Fin m) := segmentBlockEvaluation T n k π i (a i)
  exact congrArg (fun z => (segmentTensorRegroup T n k π).symm z)
    (PiTensorProduct.map_tprod e f)

set_option maxHeartbeats 3000000 in
private opaque segmentShiftedStages (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    let N := ∑ i, (k i + 1) * (n i + 1)
    letI := T.generalLinearTopologicalGroup N
    let ρ := fun i => (segmentInnerBlocks T n k π (fun i j => a i j + t i) i).representation
    { E : Representation.Equiv
        (induced T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a t)).representation
        (T.normalizedProductInduced C₀ ρ) //
      ∀ f (g : GeneralLinear N F.Carrier), inducedEval (E.symm f) g =
        segmentTensorEvaluation T n k π (fun i j => a i j + t i)
          (Induction.eval _ _ f g) } := by
  let := T.topology
  intro N ρ
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup C₀
  let : ∀ i : Fin m, IsTopologicalGroup (GeneralLinear ((C₀).size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup ((C₀).size i)
  let ξ := twistedBlocks T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a t)
  let σ := (B₀).blockTensor (fun j => (ξ j).representation)
  let A := fun i => FiniteTensor.externalSmoothObject
    (twistedBlocks T (S₀ i) (fun _ => π i) (fun j => a i j + t i))
  let E₀ := segmentInducingEquiv T n k π a t
  let e := (B₀).leviRefinementEquiv C₀ S₀ (segmentPosition k) (segmentStageRank n k) F.Carrier
  let proj := refinedLeviProjection F.Carrier C₀ S₀
  let E₀' : Representation.Equiv ((σ.comp e.symm.toMonoidHom).comp proj)
      ((RefinedInductionTensor.inducingRepresentation F T C₀ S₀ A).comp proj) :=
    Representation.Equiv.mk E₀.toLinearEquiv (fun q => E₀.isIntertwining' (proj q))
  let E₁ := Induction.smoothInducedEquiv (refinedParabolic F.Carrier C₀ S₀)
    (twistEquiv (T.refinedParabolicHalfModulus C₀ S₀) E₀')
  let E₂ := (refinedInductionTensor.{uF,max uF uV} p F T N C₀ S₀ A).some
  have hσ : IsSmooth σ := FiniteTensor.isSmooth_external _ (fun j => (ξ j).property)
  let stages := orderedRefinementInductionEquiv F T B₀ C₀ S₀ (segmentPosition k)
    (segmentStageRank n k) (segmentStageIndex n k) σ hσ
  refine ⟨stages.symm.trans (T.normalizedParabolicInducedEquiv C₀ (E₁.trans E₂.val)), ?_⟩
  intro f g
  change Induction.eval _ _
    (stages ((T.normalizedParabolicInducedEquiv C₀ (E₁.trans E₂.val)).symm f)) g = _
  rw [orderedRefinementInductionEquiv_eval]
  let h := Induction.eval _ _ f g
  let M := (Induction.FiniteProductTensorBijective.evalLinear (refinedParabolic F.Carrier C₀ S₀)
    (RefinedInductionTensor.normalizedRefinedInducingRepresentation F T C₀ S₀ A) 1).comp
    E₂.val.symm.toLinearEquiv.toLinearMap
  let L := PiTensorProduct.map (fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S₀ i).parabolic F.Carrier) (RefinedInductionTensor.blockInducingRepresentation F T C₀ S₀ A i) 1)
  have hML : M = L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change Induction.eval _ _ (E₂.val.symm (PiTensorProduct.tprod ℂ v)) 1 =
      PiTensorProduct.map _ (PiTensorProduct.tprod ℂ v)
    erw [PiTensorProduct.map_tprod]
    exact E₂.property v 1
  calc
    _ = E₀.symm (M h) := by rfl
    _ = E₀.symm (L h) := congrArg (fun z => E₀.symm (z h)) hML
    _ = _ := by rfl

private def segmentBlockCenterShift (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (i : Fin m) :
    letI := T.topology
    (twistedBlocks T C₀ (segmentInnerBlocks T n k π a) t i).representation.Equiv
      (segmentInnerBlocks T n k π (fun i j => a i j + t i) i).representation :=
  inducedCenterShiftEquiv (T := T) (B := S₀ i) (π := fun _ => π i) (a i) (t i)

private def segmentBlockCenterShiftMap (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (i : Fin (C₀).length) :
    (segmentInnerBlocks T n k π a i : Type (max uF uV)) →ₗ[ℂ]
      (segmentInnerBlocks T n k π (fun i j => a i j + t i) i : Type (max uF uV)) :=
  (centerShiftLinearEquiv (T := T) (B := S₀ i) (π := fun _ => π i) (a i) (t i)).toLinearMap

private def segmentTensorCenterShift (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ]
      BlockTensor T C₀ (segmentInnerBlocks T n k π (fun i j => a i j + t i)) :=
  PiTensorProduct.map (segmentBlockCenterShiftMap T n k π a t)

private theorem inducedEval_centerShift_atOne {N : ℕ} {B : BlockShape N}
    {ξ : Blocks.{uF,max uF uV} T B} (s : Fin B.length → ℂ) (c : ℂ)
    (v : induced T B ξ s) :
    letI := T.topology
    inducedEval (T := T) (B := B) (π := ξ) (s := fun i => s i + c)
        (inducedCenterShiftEquiv (π := ξ) s c v) 1 =
      inducedEval (T := T) (B := B) (π := ξ) (s := s) v 1 := by
  let := T.topology
  rw [inducedEval_centerShift, map_one, Units.val_one, one_smul]

set_option maxHeartbeats 600000 in
private theorem segmentTensorEvaluation_centerShift (a : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (z : BlockTensor T C₀ (segmentInnerBlocks T n k π a)) :
    segmentTensorEvaluation T n k π (fun i j => a i j + t i)
      (segmentTensorCenterShift T n k π a t z) =
        segmentTensorEvaluation T n k π a z := by
  let M := segmentBlockCenterShiftMap T n k π a t
  let L (i : Fin (C₀).length) := segmentBlockEvaluation T n k π i (fun j => a i j + t i)
  let L₀ (i : Fin (C₀).length) := segmentBlockEvaluation T n k π i (a i)
  have h (i : Fin (C₀).length) : (L i).comp (M i) = L₀ i := by
    apply LinearMap.ext
    intro v
    exact inducedEval_centerShift_atOne T (B := S₀ i) (ξ := fun _ => π i) (a i) (t i) v
  have hmap : (PiTensorProduct.map L).comp (PiTensorProduct.map M) = PiTensorProduct.map L₀ := by
    erw [← PiTensorProduct.map_comp L M]
    exact congrArg (PiTensorProduct.map (R := ℂ)) (funext h)
  exact congrArg ((segmentTensorRegroup T n k π).symm : _ → _) (LinearMap.congr_fun hmap z)

private def segmentOuterCenterShift (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (∑ i, (k i + 1) * (n i + 1))
    Representation.Equiv
      (T.normalizedProductInduced C₀
        (fun i => (segmentInnerBlocks T n k π (fun i j => a i j + t i) i).representation))
      (induced T C₀ (segmentInnerBlocks T n k π a) t).representation :=
  T.normalizedProductInducedEquiv C₀ (fun i => (segmentBlockCenterShift T n k π a t i).symm)

/-- Put the common shift of each segment on its entire inner induction and
leave the inner parameters centered. -/
def segmentInductionStages (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    Representation.Equiv
      (induced T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a t)).representation
      (induced T C₀ (segmentInnerBlocks T n k π a) t).representation :=
  (segmentShiftedStages T n k π a t).val.trans (segmentOuterCenterShift T n k π a t)

private theorem segmentInductionStages_symm_apply (a : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (f : induced T C₀ (segmentInnerBlocks T n k π a) t) :
    letI := T.topology
    (segmentInductionStages T n k π a t).symm f =
      (segmentShiftedStages T n k π a t).val.symm ((segmentOuterCenterShift T n k π a t).symm f) :=
  rfl

set_option backward.isDefEq.respectTransparency.types true in
private theorem segmentOuterCenterShift_symm_eval (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (∑ i, (k i + 1) * (n i + 1))
    Induction.eval _ _ ((segmentOuterCenterShift T n k π a t).symm f) g =
      segmentTensorCenterShift T n k π a t
        (inducedEval (T := T) (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g) :=
  rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
private theorem segmentInductionStages_symm_shiftedEval
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (∑ i, (k i + 1) * (n i + 1))
    inducedEval (T := T) (B := B₀) (π := segmentBlocks T k π)
        (s := segmentParametersWithOffsets k a t) ((segmentInductionStages T n k π a t).symm f) g =
      segmentTensorEvaluation T n k π (fun i j => a i j + t i)
        (Induction.eval _ _ ((segmentOuterCenterShift T n k π a t).symm f) g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (∑ i, (k i + 1) * (n i + 1))
  let evaluate (v : induced T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a t)) :=
    inducedEval (T := T) (B := B₀) (π := segmentBlocks T k π)
        (s := segmentParametersWithOffsets k a t) v g
  have h := congrArg evaluate (segmentInductionStages_symm_apply T n k π a t f)
  exact h.trans ((segmentShiftedStages T n k π a t).property
    ((segmentOuterCenterShift T n k π a t).symm f) g)

private theorem segmentTensorEvaluation_eq_of_centerShift
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (z : BlockTensor T C₀ (segmentInnerBlocks T n k π a))
    (z' : BlockTensor T C₀ (segmentInnerBlocks T n k π (fun i j => a i j + t i)))
    (hz : z' = segmentTensorCenterShift T n k π a t z) :
    segmentTensorEvaluation T n k π (fun i j => a i j + t i) z' =
      segmentTensorEvaluation T n k π a z := by
  rw [hz]
  exact segmentTensorEvaluation_centerShift T n k π a t z

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
private theorem segmentTensorEvaluation_outerCenterShift
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (∑ i, (k i + 1) * (n i + 1))
    segmentTensorEvaluation T n k π (fun i j => a i j + t i)
        (Induction.eval _ _ ((segmentOuterCenterShift T n k π a t).symm f) g) =
      segmentTensorEvaluation T n k π a
        (inducedEval (T := T) (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g) := by
  let := T.topology
  exact segmentTensorEvaluation_eq_of_centerShift T n k π a t _ _
    (segmentOuterCenterShift_symm_eval T n k π a t f g)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
theorem segmentInductionStages_symm_eval (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    inducedEval (T := T) (B := B₀) (π := segmentBlocks T k π)
        (s := segmentParametersWithOffsets k a t) ((segmentInductionStages T n k π a t).symm f) g =
      segmentTensorEvaluation T n k π a
        (inducedEval (T := T) (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g) :=
  (segmentInductionStages_symm_shiftedEval T n k π a t f g).trans
    (segmentTensorEvaluation_outerCenterShift T n k π a t f g)

/-- The inverse comparison acts pointwise by a parameter-independent tensor map. -/
def segmentStagesInverseChart (a : ∀ i, Fin (k i + 1) → ℂ) :
    CompactChart T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ]
      CompactChart T B₀ (segmentBlocks T k π) where
  toFun f g := segmentTensorEvaluation T n k π a (f g)
  map_add' f h := funext fun g => map_add _ (f g) (h g)
  map_smul' c f := funext fun g => map_smul _ c (f g)

theorem compactRestriction_segmentStages_symm (a : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (f : induced T C₀ (segmentInnerBlocks T n k π a) t) :
    compactRestriction ((segmentInductionStages T n k π a t).symm f) =
      segmentStagesInverseChart T n k π a (compactRestriction f) :=
  funext fun g => segmentInductionStages_symm_eval T n k π a t f g

/-- Extend the forward comparison at zero to the whole fine compact chart. -/
def segmentStagesForwardChart (a : ∀ i, Fin (k i + 1) → ℂ) :
    CompactChart T B₀ (segmentBlocks T k π) →ₗ[ℂ]
      CompactChart T C₀ (segmentInnerBlocks T n k π a) :=
  letI := T.topology
  let r : induced T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a 0) →ₗ[ℂ]
      CompactChart T B₀ (segmentBlocks T k π) := compactRestriction
  compactRestriction.comp ((segmentInductionStages T n k π a 0).toLinearMap.comp r.leftInverse)

set_option maxHeartbeats 400000 in
theorem compactRestriction_segmentStages (a : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (f : induced T B₀ (segmentBlocks T k π)
      (segmentParametersWithOffsets k a t)) :
    letI := T.topology
    compactRestriction (segmentInductionStages T n k π a t f) =
      segmentStagesForwardChart T n k π a (compactRestriction f) := by
  let := T.topology
  let E := segmentInductionStages T n k π a
  let r : induced T B₀ (segmentBlocks T k π) (segmentParametersWithOffsets k a 0) →ₗ[ℂ]
      CompactChart T B₀ (segmentBlocks T k π) := compactRestriction
  let x := extendParameter (E t f) 0
  have hx : r ((E 0).symm x) = compactRestriction f := by
    change compactRestriction ((E 0).symm x) = _
    rw [compactRestriction_segmentStages_symm]
    change segmentStagesInverseChart T n k π a (compactRestriction (extendParameter (E t f) 0)) = _
    rw [compactRestriction_extendParameter, ← compactRestriction_segmentStages_symm T n k π a t,
      (E t).symm_apply_apply]
  have hr : r.leftInverse (compactRestriction f) = (E 0).symm x := by
    rw [← hx]
    have hrinj : Function.Injective r :=
      compactRestriction_injective (B := B₀) (π := segmentBlocks T k π) (segmentParametersWithOffsets k a 0)
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hrinj) _
  change _ = compactRestriction (E 0 (r.leftInverse (compactRestriction f)))
  rw [hr, (E 0).apply_symm_apply]
  exact (compactRestriction_extendParameter (E t f) 0).symm

end Langlands.NormalizedIntertwining

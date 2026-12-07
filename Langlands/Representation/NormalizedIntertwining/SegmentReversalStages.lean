import Langlands.Representation.NormalizedIntertwining.SegmentInductionStages

/-! Induction in stages on the target of an internal segment reversal. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private theorem blocks_heq_of_pointwise_heq {N : ℕ} {B D : BlockShape N}
    (h : B = D) (ρ : Blocks.{uF, uV} T B) (τ : Blocks.{uF, uV} T D)
    (hρ : ∀ i, HEq (ρ (Fin.cast (congrArg BlockShape.length h.symm) i)) (τ i)) :
    HEq ρ τ := by
  subst D
  exact heq_of_eq (funext fun i => eq_of_heq (hρ i))

private def blockTensorEquivOfShapeEq {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ) :
    BlockTensor T B ρ ≃ₗ[ℂ] BlockTensor T D τ := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ
  exact LinearEquiv.refl ℂ _

private theorem blockTensorEquivOfShapeEq_tprod {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    (v : ∀ i, (ρ i : Type uV)) (z : ∀ j, (τ j : Type uV))
    (hv : ∀ i j, i.val = j.val → HEq (v i) (z j)) :
    blockTensorEquivOfShapeEq T h hρ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ z := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ
  have hz : v = z := funext fun i => eq_of_heq (hv i i rfl)
  subst z
  rfl

private def inducedEquivOfShapeEq {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t) :
    letI := T.topology
    (induced T B ρ s).representation.Equiv (induced T D τ t).representation := by
  let := T.topology
  subst D
  have hρ' := eq_of_heq hρ
  have hst' := eq_of_heq hst
  subst τ t
  exact Representation.Equiv.refl _

private theorem inducedEquivOfShapeEq_symm_eval {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t)
    (f : induced T D τ t) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    inducedEval (T := T) (B := B) (π := ρ) (s := s)
        ((inducedEquivOfShapeEq T h hρ hst).symm f) g =
      (blockTensorEquivOfShapeEq T h hρ).symm (inducedEval (π := τ) (s := t) f g) := by
  let := T.topology
  subst D
  have hρ' := eq_of_heq hρ
  have hst' := eq_of_heq hst
  subst τ t
  rfl

variable {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π

private theorem segmentReversal_segmentIndex (j : Fin (B₀).length) :
    ((segmentPosition k).symm ((w).symm j)).1 = ((segmentPosition k).symm j).1 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  simp

private theorem permutedSegmentBlocks_heq : HEq (permutedBlocks w ρ₀) ρ₀ := by
  apply blocks_heq_of_pointwise_heq T (permutedShape_segmentReversal n k)
  intro j
  change HEq (π ((segmentPosition k).symm ((w).symm j)).1) (π ((segmentPosition k).symm j).1)
  have h := segmentReversal_segmentIndex n k j
  generalize ((segmentPosition k).symm ((w).symm j)).1 = l at h ⊢
  cases h
  rfl

private theorem segmentParametersWithOffsets_position
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) (i : Fin m) (j : Fin (k i + 1)) :
    segmentParametersWithOffsets k a t (segmentPosition k ⟨i, j⟩) = a i j + t i := by
  unfold segmentParametersWithOffsets
  rw [Equiv.symm_apply_apply]

/-- Permuting the fine parameters by the segment reversal reverses the offsets
in every segment and preserves its center. -/
theorem permutedParameter_segmentParametersWithOffsets
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t) =
      segmentParametersWithOffsets k (fun i j => a i j.rev) t := by
  funext j
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  have h : (w⁻¹) (segmentPosition k ⟨i, c⟩) = segmentPosition k ⟨i, c.rev⟩ := by
    change (w).symm (segmentPosition k ⟨i, c⟩) = _
    simp
  change segmentParametersWithOffsets k a t (w⁻¹ (segmentPosition k ⟨i, c⟩)) = _
  rw [h, segmentParametersWithOffsets_position, segmentParametersWithOffsets_position]

/-- Identify the permuted tensor with the tensor on the original fine shape by
matching the positions of equal block representations. -/
def segmentReversalTensorEquiv :
    BlockTensor T (permutedShape B₀ w) (permutedBlocks w ρ₀) ≃ₗ[ℂ] BlockTensor T B₀ ρ₀ :=
  blockTensorEquivOfShapeEq T (permutedShape_segmentReversal n k)
    (permutedSegmentBlocks_heq T n k π)

/-- Shape transport sends a pure tensor to the tensor of the same entries at matching positions. -/
theorem segmentReversalTensorEquiv_tprod
    (v : ∀ i, (permutedBlocks (T := T) (B := B₀) w ρ₀ i : Type (max uF uV)))
    (z : ∀ j, (ρ₀ j : Type (max uF uV)))
    (hv : ∀ i j, i.val = j.val → HEq (v i) (z j)) :
    segmentReversalTensorEquiv T n k π (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ z :=
  blockTensorEquivOfShapeEq_tprod T (permutedShape_segmentReversal n k)
    (permutedSegmentBlocks_heq T n k π) v z hv

/-- The copies of the original representation in a single segment. -/
abbrev segmentLocalBlocks (i : Fin m) : Blocks.{uF, max uF uV} T (S₀ i) :=
  fun _ => π i

local notation "D₀" => segmentLocalBlocks T n k π

private theorem permutedShape_segmentLocalReversal (i : Fin m) :
    permutedShape (S₀ i) Fin.revPerm = S₀ i :=
  BlockShape.ext_of_size rfl (fun _ => rfl)

private theorem permutedSegmentLocalBlocks_heq (i : Fin m) :
    HEq (permutedBlocks Fin.revPerm (D₀ i)) (D₀ i) :=
  blocks_heq_of_pointwise_heq T (permutedShape_segmentLocalReversal n k i)
    _ _ (fun _ => HEq.rfl)

/-- Identify the permuted local tensor with the tensor on the original local shape. -/
def segmentLocalReversalTensorEquiv (i : Fin m) :
    BlockTensor T (permutedShape (S₀ i) Fin.revPerm)
      (permutedBlocks Fin.revPerm (D₀ i)) ≃ₗ[ℂ] BlockTensor T (S₀ i) (D₀ i) :=
  blockTensorEquivOfShapeEq T (permutedShape_segmentLocalReversal n k i)
    (permutedSegmentLocalBlocks_heq T n k π i)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Transport a section of the locally permuted induction to the same shape with reversed offsets. -/
def segmentLocalReverseShapeEquiv (i : Fin m) (a : Fin (k i + 1) → ℂ) :
    letI := T.topology
    (induced T (permutedShape (S₀ i) Fin.revPerm)
      (permutedBlocks Fin.revPerm (D₀ i)) (permutedParameter Fin.revPerm a)).representation.Equiv
      (induced T (S₀ i) (D₀ i) (fun j => a j.rev)).representation := by
  let := T.topology
  exact inducedEquivOfShapeEq.{uF, max uF uV} T
    (B := permutedShape (S₀ i) Fin.revPerm) (D := S₀ i) (permutedShape_segmentLocalReversal n k i)
    (ρ := permutedBlocks Fin.revPerm (D₀ i)) (τ := D₀ i)
    (s := permutedParameter Fin.revPerm a) (t := fun j => a j.rev)
    (permutedSegmentLocalBlocks_heq T n k π i) HEq.rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
theorem segmentLocalReverseShapeEquiv_symm_eval
    (i : Fin m) (a : Fin (k i + 1) → ℂ) (f : induced T (S₀ i) (D₀ i) (fun j => a j.rev))
    (g : GeneralLinear ((C₀).size i) F.Carrier) :
    inducedEval (B := permutedShape (S₀ i) Fin.revPerm) (π := permutedBlocks Fin.revPerm (D₀ i))
        (s := permutedParameter Fin.revPerm a) ((segmentLocalReverseShapeEquiv T n k π i a).symm f) g =
      (segmentLocalReversalTensorEquiv T n k π i).symm
        (inducedEval (B := S₀ i) (π := D₀ i) (s := fun j => a j.rev) f g) :=
  inducedEquivOfShapeEq_symm_eval T (permutedShape_segmentLocalReversal n k i)
    (permutedSegmentLocalBlocks_heq T n k π i) HEq.rfl f g

/-- Local reversal on tensors, followed by identifying the repeated block factors. -/
def segmentLocalReversalTensor (i : Fin m) :
    BlockTensor T (S₀ i) (D₀ i) ≃ₗ[ℂ] BlockTensor T (S₀ i) (D₀ i) :=
  (PiTensorProduct.reindex ℂ (fun _ : Fin (k i + 1) => (π i : Type (max uF uV)))
    Fin.revPerm).trans (segmentLocalReversalTensorEquiv T n k π i)

/-- Fine reversal on tensors, followed by identifying the repeated block factors. -/
def segmentFullReversalTensor :
    BlockTensor T B₀ ρ₀ ≃ₗ[ℂ] BlockTensor T B₀ ρ₀ :=
  (PiTensorProduct.reindex ℂ (fun j => (ρ₀ j : Type (max uF uV))) w).trans
    (segmentReversalTensorEquiv T n k π)

set_option backward.isDefEq.respectTransparency.types true in
private theorem segmentLocalReversalTensor_tprod (i : Fin m)
    (v : Fin (k i + 1) → (π i : Type (max uF uV))) :
    segmentLocalReversalTensor T n k π i (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun j => v j.rev) := by
  let E := segmentLocalReversalTensorEquiv T n k π i
  have hr := PiTensorProduct.reindex_tprod (R := ℂ)
    (s := fun _ : Fin (k i + 1) => (π i : Type (max uF uV))) Fin.revPerm v
  refine (congrArg (E : _ → _) hr).trans ?_
  refine blockTensorEquivOfShapeEq_tprod T (permutedShape_segmentLocalReversal n k i)
    (permutedSegmentLocalBlocks_heq T n k π i) _ _ ?_
  intro j j' h
  have hj : j = j' := Fin.ext h
  subst j'
  rfl

private def segmentReverseFactor {j : Fin (B₀).length} (v : ρ₀ ((w).symm j)) : ρ₀ j :=
  cast (congrArg (fun i => (π i : Type (max uF uV))) (segmentReversal_segmentIndex n k j)) v

private theorem segmentReverseFactor_heq {j : Fin (B₀).length} (v : ρ₀ ((w).symm j)) :
    HEq (segmentReverseFactor T n k π v) v :=
  cast_heq _ _

private theorem segmentFullReversalTensor_tprod (v : ∀ j, (ρ₀ j : Type (max uF uV))) :
    segmentFullReversalTensor T n k π (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun j => segmentReverseFactor T n k π (v ((w).symm j))) := by
  refine (congrArg (segmentReversalTensorEquiv T n k π : _ → _)
    (PiTensorProduct.reindex_tprod w v)).trans ?_
  refine blockTensorEquivOfShapeEq_tprod T (permutedShape_segmentReversal n k)
    (permutedSegmentBlocks_heq T n k π) _ _ ?_
  intro j j' h
  have hj : j = j' := Fin.ext h
  subst j'
  exact (segmentReverseFactor_heq T n k π (v ((w).symm j))).symm

set_option maxHeartbeats 1800000 in
private theorem segmentFullReversalTensor_regroup :
    (segmentTensorRegroup T n k π).toLinearMap.comp (segmentFullReversalTensor T n k π).toLinearMap =
      (PiTensorProduct.map (fun i => (segmentLocalReversalTensor T n k π i).toLinearMap)).comp
        (segmentTensorRegroup T n k π).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  let r := segmentTensorRegroup T n k π
  let L (i : Fin m) := segmentLocalReversalTensor T n k π i
  change r (segmentFullReversalTensor T n k π (PiTensorProduct.tprod ℂ v)) =
    PiTensorProduct.map (fun i => (L i).toLinearMap) (r (PiTensorProduct.tprod ℂ v))
  erw [segmentFullReversalTensor_tprod, segmentTensorRegroup_tprod T n k π v,
    segmentTensorRegroup_tprod, PiTensorProduct.map_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun i => ?_)
  erw [LinearEquiv.coe_coe, segmentLocalReversalTensor_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun j => eq_of_heq ?_)
  let e := segmentPosition k
  have h : (w).symm (e ⟨i, j⟩) = e ⟨i, j.rev⟩ := by simp [e]
  have hv : HEq (v ((w).symm (e ⟨i, j⟩))) (v (e ⟨i, j.rev⟩)) := by rw [h]
  have hl := segmentOccurrenceEquiv_heq T n k π (e.symm_apply_apply ⟨i, j⟩)
    (segmentReverseFactor T n k π (v ((w).symm (e ⟨i, j⟩))))
  have hm := segmentReverseFactor_heq T n k π (v ((w).symm (e ⟨i, j⟩)))
  have hr := segmentOccurrenceEquiv_heq T n k π (e.symm_apply_apply ⟨i, j.rev⟩)
    (v (e ⟨i, j.rev⟩))
  exact hl.trans (hm.trans (hv.trans hr.symm))

set_option maxHeartbeats 600000 in
theorem segmentFullReversalTensor_symm_regroup_tprod
    (z : ∀ i, BlockTensor T (S₀ i) (D₀ i)) :
    (segmentFullReversalTensor T n k π).symm
        ((segmentTensorRegroup T n k π).symm (PiTensorProduct.tprod ℂ z)) =
      (segmentTensorRegroup T n k π).symm
        (PiTensorProduct.tprod ℂ (fun i => (segmentLocalReversalTensor T n k π i).symm (z i))) := by
  let r := segmentTensorRegroup T n k π
  let W := segmentFullReversalTensor T n k π
  let L (i : Fin m) := segmentLocalReversalTensor T n k π i
  let y := r.symm (PiTensorProduct.tprod ℂ (fun i => (L i).symm (z i)))
  apply W.injective
  apply r.injective
  change r (W (W.symm (r.symm (PiTensorProduct.tprod ℂ z)))) = r (W y)
  rw [W.apply_symm_apply, r.apply_symm_apply]
  have h := DFunLike.congr_fun (segmentFullReversalTensor_regroup T n k π) y
  change r (W y) = PiTensorProduct.map (fun i => (L i).toLinearMap) (r y) at h
  rw [h]
  change PiTensorProduct.tprod ℂ z =
    PiTensorProduct.map (fun i => (L i).toLinearMap)
      (r (r.symm (PiTensorProduct.tprod ℂ (fun i => (L i).symm (z i)))))
  rw [r.apply_symm_apply]
  exact (congrArg (PiTensorProduct.tprod ℂ) (funext fun i =>
    ((L i).apply_symm_apply (z i)).symm)).trans
      (PiTensorProduct.map_tprod (fun i => (L i).toLinearMap) (fun i => (L i).symm (z i))).symm

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private def segmentReverseShapeEquiv (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    (induced T (permutedShape B₀ w) (permutedBlocks w ρ₀)
      (permutedParameter w (segmentParametersWithOffsets k a t))).representation.Equiv
      (induced T B₀ ρ₀ (segmentParametersWithOffsets k (fun i j => a i j.rev) t)).representation := by
  let := T.topology
  exact inducedEquivOfShapeEq.{uF, max uF uV} T (B := permutedShape B₀ w) (D := B₀)
    (permutedShape_segmentReversal n k)
    (ρ := permutedBlocks (T := T) (B := B₀) w ρ₀) (τ := ρ₀)
    (s := permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t))
    (t := segmentParametersWithOffsets k (fun i j => a i j.rev) t)
    (permutedSegmentBlocks_heq T n k π)
    (heq_of_eq (permutedParameter_segmentParametersWithOffsets n k a t))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Put the reversed fine induction in stages with the offsets in reversed order
inside each segment. -/
def segmentReverseInductionStages (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) :
    letI := T.topology
    (induced T (permutedShape B₀ w) (permutedBlocks w ρ₀)
      (permutedParameter w (segmentParametersWithOffsets k a t))).representation.Equiv
      (induced T C₀ (segmentInnerBlocks T n k π (fun i j => a i j.rev)) t).representation :=
  (segmentReverseShapeEquiv T n k π a t).trans
    (segmentInductionStages T n k π (fun i j => a i j.rev) t)

set_option maxHeartbeats 600000 in
theorem segmentReverseInductionStages_symm_eval
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π (fun i j => a i j.rev)) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    inducedEval (T := T) (B := permutedShape B₀ w) (π := permutedBlocks w ρ₀)
        (s := permutedParameter w (segmentParametersWithOffsets k a t))
        ((segmentReverseInductionStages T n k π a t).symm f) g =
      (segmentReversalTensorEquiv T n k π).symm
        (segmentTensorEvaluation T n k π (fun i j => a i j.rev)
          (inducedEval (π := segmentInnerBlocks T n k π (fun i j => a i j.rev)) (s := t) f g)) := by
  let := T.topology
  let v : induced T B₀ ρ₀ (segmentParametersWithOffsets k (fun i j => a i j.rev) t) :=
    (segmentInductionStages T n k π (fun i j => a i j.rev) t).symm f
  have h := inducedEquivOfShapeEq_symm_eval T (permutedShape_segmentReversal n k)
    (permutedSegmentBlocks_heq T n k π)
    (heq_of_eq (permutedParameter_segmentParametersWithOffsets n k a t)) v g
  have h' := segmentInductionStages_symm_eval T n k π (fun i j => a i j.rev) t f g
  exact h.trans (congrArg ((segmentReversalTensorEquiv T n k π).symm : _ → _) h')

/-- The parameter-independent inverse chart map for the target of the reversal. -/
def segmentReverseStagesInverseChart (a : ∀ i, Fin (k i + 1) → ℂ) :
    CompactChart T C₀ (segmentInnerBlocks T n k π (fun i j => a i j.rev)) →ₗ[ℂ]
      CompactChart T (permutedShape B₀ w) (permutedBlocks w ρ₀) where
  toFun f g := (segmentReversalTensorEquiv T n k π).symm
    (segmentTensorEvaluation T n k π (fun i j => a i j.rev) (f g))
  map_add' f h := funext fun g => map_add
    ((segmentReversalTensorEquiv T n k π).symm.toLinearMap.comp
      (segmentTensorEvaluation T n k π (fun i j => a i j.rev))) (f g) (h g)
  map_smul' c f := funext fun g => map_smul
    ((segmentReversalTensorEquiv T n k π).symm.toLinearMap.comp
      (segmentTensorEvaluation T n k π (fun i j => a i j.rev))) c (f g)

theorem compactRestriction_segmentReverseStages_symm
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π (fun i j => a i j.rev)) t) :
    compactRestriction ((segmentReverseInductionStages T n k π a t).symm f) =
      segmentReverseStagesInverseChart T n k π a (compactRestriction f) :=
  funext fun g => segmentReverseInductionStages_symm_eval T n k π a t f g

end Langlands.NormalizedIntertwining

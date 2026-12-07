import Langlands.Representation.NormalizedIntertwining.SegmentReversalIntegral

/-! Simultaneous reversal in the common convergence chamber. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory Parabolic
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π
local notation "D₀" => segmentLocalBlocks T n k π

section Reversal

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Transport a local intertwining map to the original shape with reversed offsets. -/
def segmentLocalReversalInStages (a : ∀ i, Fin (k i + 1) → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a) (i : Fin m) :
    letI := T.topology
    (segmentInnerBlocks T n k π a i).representation.IntertwiningMap
      (segmentInnerBlocks T n k π (fun i j => a i j.rev) i).representation :=
  let := T.topology
  (segmentLocalReverseShapeEquiv T n k π i (a i)).toIntertwiningMap.comp (A i)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Induce the transported local reversals at the given centers. -/
def segmentReversalInducedMap (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a) :
    InducedMap T C₀ (segmentInnerBlocks T n k π a) t
      (segmentInnerBlocks T n k π (fun i j => a i j.rev)) t :=
  inducedBlockMap (T := T) (B := C₀)
    (π := segmentInnerBlocks T n k π a) (π' := segmentInnerBlocks T n k π (fun i j => a i j.rev))
    (segmentLocalReversalInStages T n k π a A) t

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- The operator between the fine inductions obtained from the local reversals. -/
def segmentReversalMapInStages (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a) :
    InducedMap T B₀ ρ₀ (segmentParametersWithOffsets k a t)
      (B' := permutedShape B₀ w) (permutedBlocks (T := T) (B := B₀) w ρ₀)
      (permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)) := by
  let := T.topology
  let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let H := @segmentReverseInductionStages.{uF, uV} p _ F T m n k π a t
  let M := @segmentReversalInducedMap.{uF, uV} p _ F T m n k π a t A
  let J := M.comp E.toIntertwiningMap
  exact H.symm.toIntertwiningMap.comp J

private abbrev segmentWeylLevi : (C₀).Levi F.Carrier :=
  fun i => weylRepresentative (S₀ i) Fin.revPerm

private theorem determinantNorm_segmentWeylLevi (i : Fin m) :
    T.determinantNorm ((C₀).size i) (segmentWeylLevi (F := F) n k i) = 1 :=
  determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (segmentWeylLevi n k i)
    (weylRepresentative_mem_maximalCompact T (S₀ i) Fin.revPerm)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
private theorem segmentReversalBlockValue_eq
    (a : ∀ i, Fin (k i + 1) → ℂ) (A : SegmentLocalReversal.{uF, uV} T n k π a)
    (i : Fin m) (v : segmentInnerBlocks T n k π a i) :
    letI := T.topology
    segmentReversalBlockValue T n k π a A i v =
      (segmentLocalReversalTensor T n k π i).symm
        (inducedEval (T := T) (B := S₀ i) (π := D₀ i) (s := fun j => a i j.rev)
          (segmentLocalReversalInStages T n k π a A i v) (segmentWeylLevi n k i)) := by
  let := T.topology
  let b : GeneralLinear ((C₀).size i) F.Carrier := segmentWeylLevi (F := F) n k i
  let S := permutedShape (S₀ i) Fin.revPerm
  let D := permutedBlocks (T := T) (B := S₀ i) Fin.revPerm (D₀ i)
  let s := permutedParameter (B := S₀ i) Fin.revPerm (a i)
  let f : induced T S D s := A i v
  let E := segmentLocalReverseShapeEquiv T n k π i (a i)
  let f' := E f
  let R : BlockTensor T (S₀ i) (D₀ i) ≃ₗ[ℂ] BlockTensor T S D :=
    PiTensorProduct.reindex ℂ (fun _ : Fin (k i + 1) => (π i : Type (max uF uV))) Fin.revPerm
  let ev (v' : induced T S D s) : BlockTensor T S D :=
    inducedEval (T := T) (B := S) (π := D) (s := s) v' b
  let z := inducedEval (T := T) (B := S₀ i) f' b
  let J := (segmentLocalReversalTensorEquiv T n k π i).symm
  change R.symm (ev f) = R.symm (J z)
  have h₁ : ev f = ev (E.symm f') :=
    congrArg ev (E.symm_apply_apply f).symm
  let h₂ := @segmentLocalReverseShapeEquiv_symm_eval.{uF, uV} p _ F T m n k π i (a i) f' b
  exact congrArg (R.symm : BlockTensor T S D → BlockTensor T (S₀ i) (D₀ i)) (h₁.trans h₂)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1200000 in
private def segmentStagedTensorValue
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) (A : SegmentLocalReversal.{uF, uV} T n k π a) :
    BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ] BlockTensor T B₀ ρ₀ :=
  let := T.topology
  (segmentFullReversalTensor T n k π).symm.toLinearMap.comp
    ((segmentTensorAtLevi T n k π (fun i j => a i j.rev) t (segmentWeylLevi n k)).comp
      (PiTensorProduct.map (fun i => (segmentLocalReversalInStages T n k π a A i).toLinearMap)))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 300000 in
private theorem segmentReversalTensorValue_eq (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a) :
    let X := @segmentReversalTensorValue.{uF, uV} p _ F T m n k π a A
    let Y := @segmentStagedTensorValue.{uF, uV} p _ F T m n k π a t A
    X = Y := by
  let := T.topology
  dsimp only
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let r := segmentTensorRegroup T n k π
  let Q := segmentFullReversalTensor T n k π
  let a' : ∀ i, Fin (k i + 1) → ℂ := fun i j => a i j.rev
  let b := segmentWeylLevi (F := F) n k
  let L := segmentTensorAtLevi T n k π a' t b
  let C (i : Fin m) := (segmentLocalReversalInStages T n k π a A i).toLinearMap
  let z (i : Fin m) := inducedEval (T := T) (B := S₀ i) (C i (v i)) (b i)
  let hmap := PiTensorProduct.map_tprod (R := ℂ) C v
  let h₁ := congrArg (fun x => Q.symm (L x)) hmap
  let h₂ := @segmentTensorAtLevi_tprod.{uF, uV} p _ F T m n k π a' t b
    (determinantNorm_segmentWeylLevi T n k) (fun i => C i (v i))
  let h₃ := @segmentFullReversalTensor_symm_regroup_tprod.{uF, uV} p _ F T m n k π z
  let regroup (x : ∀ i, BlockTensor T (S₀ i) (D₀ i)) := r.symm (PiTensorProduct.tprod ℂ x)
  let he := funext fun i : Fin m => @segmentReversalBlockValue_eq.{uF, uV} p _ F T m n k π a A i (v i)
  let hv := @segmentReversalTensorValue_tprod.{uF, uV} p _ F T m n k π a A v
  let h₄ := hv.trans (congrArg regroup he)
  exact h₄.trans ((h₁.trans ((congrArg (Q.symm : _ → _) h₂).trans h₃)).symm)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 300000 in
private def segmentReverseEval (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T (permutedShape B₀ w) (permutedBlocks (T := T) (B := B₀) w ρ₀)
      (permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)))
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) : BlockTensor T B₀ ρ₀ :=
  (PiTensorProduct.reindex ℂ (fun j => (ρ₀ j : Type (max uF uV))) w).symm
    (inducedEval (T := T) (B := permutedShape B₀ w)
      (π := permutedBlocks (T := T) (B := B₀) w ρ₀)
      (s := permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)) f g)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 300000 in
private theorem segmentReversal_stage_eval
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    letI := T.topology
    let M := @segmentReversalInducedMap.{uF, uV} p _ F T m n k π a t A
    let H := @segmentReverseInductionStages.{uF, uV} p _ F T m n k π a t
    let ev := @segmentReverseEval.{uF, uV} p _ F T m n k π a t
    let L := @segmentReversalTensorValue.{uF, uV} p _ F T m n k π a A
    ev (H.symm (M f)) (weylRepresentative B₀ w * g) =
      L (inducedEval (T := T) (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g) := by
  let := T.topology
  let D := @segmentInnerBlocks.{uF, uV} p _ F T m n k π a
  let a' : ∀ i, Fin (k i + 1) → ℂ := fun i j => a i j.rev
  let D' := @segmentInnerBlocks.{uF, uV} p _ F T m n k π a'
  let M := @segmentReversalInducedMap.{uF, uV} p _ F T m n k π a t A
  let R := PiTensorProduct.reindex ℂ (fun j => (ρ₀ j : Type (max uF uV))) w
  let Q := segmentFullReversalTensor T n k π
  let q := weylRepresentative (F := F) B₀ w
  let b := segmentWeylLevi (F := F) n k
  let L := segmentTensorAtLevi T n k π a' t b
  let z := inducedEval (T := T) (B := C₀) (π := D) (s := t) f g
  let δ := inducedEval (T := T) (B := C₀) (M f)
  let F₁ := @segmentTensorEvaluation.{uF, uV} p _ F T m n k π a'
  let C₁ (i : Fin m) := (@segmentLocalReversalInStages.{uF, uV} p _ F T m n k π a A i).toLinearMap
  let C := PiTensorProduct.map (R := ℂ) C₁
  let hstage := @segmentReverseInductionStages_symm_eval.{uF, uV} p _ F T m n k π a t (M f) (q * g)
  let h₁ := congrArg (R.symm : _ → _) hstage
  have hq : q = (C₀).leviEmbedding F.Carrier b := weylRepresentative_segmentReversal n k F
  let hcov := @segmentTensorAtLevi_eval.{uF, uV} p _ F T m n k π a' t (M f) b g
    (determinantNorm_segmentWeylLevi T n k)
  let h₂ := (congrArg (fun y => F₁ (δ (y * g))) hq).trans hcov
  let h₃ := @inducedEval_inducedBlockMap.{uF, max uF uV} p _ F T _ C₀ D D'
    (@segmentLocalReversalInStages.{uF, uV} p _ F T m n k π a A) t f g
  let h₄ := DFunLike.congr_fun (@segmentReversalTensorValue_eq.{uF, uV} p _ F T m n k π a t A) z
  exact h₁.trans ((congrArg (Q.symm : _ → _) (h₂.trans (congrArg L h₃))).trans h₄.symm)

variable [MeasurableSpace F.Carrier]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- In the domain where the integrals represent the operators, simultaneous reversal
is obtained by inducing the tensor product of the local reversals. -/
theorem segmentReversal_integral_inStages
    (μ : Measure F.Carrier) [SigmaFinite μ] (hF : letI := T.topology; BorelSpace F.Carrier)
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := T.topology; ∀ i, (π i).IsAdmissible)
    (A : SegmentLocalReversal.{uF, uV} T n k π a)
    (hA : ∀ i : Fin m, IsIntertwiningIntegral (T := T) (B := S₀ i)
      μ Fin.revPerm (D₀ i) (a i) (A i))
    (P : InducedMap T B₀ ρ₀ (segmentParametersWithOffsets k a t)
      (B' := permutedShape B₀ w) (permutedBlocks (T := T) (B := B₀) w ρ₀)
      (permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)))
    (hP : IsIntertwiningIntegral (T := T) (B := B₀)
      μ w ρ₀ (segmentParametersWithOffsets k a t) P) :
    let M := @segmentReversalMapInStages.{uF, uV} p _ F T m n k π a t A
    P = M := by
  let := T.topology
  let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let H := @segmentReverseInductionStages.{uF, uV} p _ F T m n k π a t
  let D := @segmentInnerBlocks.{uF, uV} p _ F T m n k π a
  let M := @segmentReversalInducedMap.{uF, uV} p _ F T m n k π a t A
  let q := weylRepresentative (F := F) B₀ w
  let R := PiTensorProduct.reindex ℂ (fun j => (ρ₀ j : Type (max uF uV))) w
  let ev := inducedEval (T := T) (B := permutedShape B₀ w)
    (π := permutedBlocks (T := T) (B := B₀) w ρ₀)
    (s := permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t))
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change ev (P f) g = ev (H.symm (M (E f))) g
  let z := segmentReversalTensorValue T n k π a A
    (inducedEval (T := T) (B := C₀) (π := D) (s := t) (E f) (q⁻¹ * g))
  let h := segmentReversal_integral_eval.{uF, uV} (F := F) T n k π μ hF a t hπ A hA P hP
    (E f) (q⁻¹ * g)
  let he := @segmentReversal_stage_eval.{uF, uV} p _ F T m n k π a t A (E f) (q⁻¹ * g)
  have hg : q * (q⁻¹ * g) = g := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  apply R.symm.injective
  calc
    R.symm (ev (P f) g) = R.symm (ev (P (E.symm (E f))) (q * (q⁻¹ * g))) :=
      congrArg₂ (fun f' g' => R.symm (ev (P f') g')) (E.symm_apply_apply f).symm hg.symm
    _ = z := h
    _ = R.symm (ev (H.symm (M (E f))) (q * (q⁻¹ * g))) := he.symm
    _ = R.symm (ev (H.symm (M (E f))) g) :=
      congrArg (fun g' => R.symm (ev (H.symm (M (E f))) g')) hg

end Reversal

end Langlands.NormalizedIntertwining

import Langlands.Representation.NormalizedIntertwining.SegmentReversalIntegral

/-! Compact restrictions under variation of the inner parameters. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "C₀" => segmentBlockShape n k
local notation "B₀" => segmentShape n k
local notation "S₀" => segmentRefinement n k
local notation "ρ₀" => segmentBlocks T k π
local notation "D₀" => segmentLocalBlocks T n k π
local notation "N₀" => (∑ i, (k i + 1) * (n i + 1))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Extend a local section with its compact restriction fixed. -/
def segmentLocalFlat (i : Fin m) (b c : Fin (k i + 1) → ℂ) :
    (induced T (S₀ i) (D₀ i) b : Type (max uF uV)) →ₗ[ℂ]
      (induced T (S₀ i) (D₀ i) c : Type (max uF uV)) :=
  (@extendParameterEquiv.{uF, max uF uV} p _ F T ((C₀).size i) (S₀ i) (D₀ i) b c).toLinearMap

private theorem refinedFunctions_eq_of_compactEval_eq {N : ℕ} (C : BlockShape N)
    (S : BlockRefinement C) (A : RefinedInductionTensor.Factors.{uF, uV} F T C S)
    {z z' : RefinedInductionTensor.RefinedFunctions F T C S A}
    (h : letI := T.topology
      ∀ b : C.Levi F.Carrier, (∀ i, b i ∈ maximalCompact T (C.size i)) →
      Induction.eval _ _ z b = Induction.eval _ _ z' b) :
    z = z' := by
  let := T.topology
  let μ := RefinedInductionTensor.normalizedRefinedInducingRepresentation F T C S A
  let P := refinedParabolic F.Carrier C S
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext P μ
  intro b
  choose q hq x₀ hx he using fun i : Fin C.length =>
    exists_parabolic_mul_maximalCompact T (S i) (b i)
  let q' : P := ⟨q, (mem_refinedParabolic F.Carrier C S q).mpr hq⟩
  let x : C.Levi F.Carrier := x₀
  have hb : b = (q' : C.Levi F.Carrier) * x := funext he
  rw [hb, Induction.eval_covariant, Induction.eval_covariant, h x hx]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- The product of the local maximal compact subgroups separates the inner tensors. -/
theorem segmentTensor_eq_of_eval_eq
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    {z z' : BlockTensor T C₀ (segmentInnerBlocks T n k π a)}
    (h : ∀ b : (C₀).Levi F.Carrier, (∀ i, b i ∈ maximalCompact T ((C₀).size i)) →
      segmentTensorAtLevi T n k π a t b z = segmentTensorAtLevi T n k π a t b z') :
    z = z' := by
  let := T.topology
  let A (i : Fin m) := FiniteTensor.externalSmoothObject
    (twistedBlocks T (S₀ i) (D₀ i) (a i))
  let E := (refinedInductionTensor.{uF,max uF uV} p F T N₀ C₀ S₀ A).some
  let μ := RefinedInductionTensor.normalizedRefinedInducingRepresentation F T C₀ S₀ A
  let P := refinedParabolic F.Carrier C₀ S₀
  let R := segmentTensorRegroup.{uF, uV} T n k π
  let e : BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ]
      RefinedInductionTensor.RefinedFunctions F T C₀ S₀ A :=
    E.val.symm.toLinearEquiv.toLinearMap
  let ev (b : (C₀).Levi F.Carrier) :=
    Induction.FiniteProductTensorBijective.evalLinear P μ b
  have hK (b : (C₀).Levi F.Carrier) (hb : ∀ i, b i ∈ maximalCompact T ((C₀).size i)) :
      R.symm.toLinearMap.comp ((ev b).comp e) =
        segmentTensorAtLevi.{uF, uV} T n k π a t b := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change R.symm (Induction.eval P μ (E.val.symm (PiTensorProduct.tprod ℂ v)) b) = _
    exact (congrArg (R.symm : _ → _) (E.property v b)).trans
      (segmentTensorAtLevi_tprod.{uF, uV} T n k π a t b
        (fun i => determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (b i) (hb i)) v).symm
  apply E.val.symm.injective
  refine refinedFunctions_eq_of_compactEval_eq T C₀ S₀ A (fun b hb => R.symm.injective ?_)
  let h₀ := LinearMap.congr_fun (hK b hb)
  exact (h₀ z).trans ((h b hb).trans (h₀ z').symm)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2500000 in
/-- In the compact picture, varying the fine parameters extends each local section
with its own compact restriction fixed. -/
theorem segmentStageTensor_extendParameter
    (a b : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T B₀ ρ₀ (segmentParametersWithOffsets k a t))
    (g : maximalCompact T N₀) :
    letI := T.topology
    inducedEval (segmentInductionStages T n k π b t
      (extendParameter f (segmentParametersWithOffsets k b t))) g =
      PiTensorProduct.map (fun i => segmentLocalFlat T n k π i (a i) (b i))
        (inducedEval (segmentInductionStages T n k π a t f) g) := by
  let := T.topology
  let := T.valuativeRel
  let f' := extendParameter (T := T) (B := B₀) (π := ρ₀) f (segmentParametersWithOffsets k b t)
  let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let E' := @segmentInductionStages.{uF, uV} p _ F T m n k π b t
  let L : BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ]
      BlockTensor T C₀ (segmentInnerBlocks T n k π b) :=
    PiTensorProduct.map (fun i => segmentLocalFlat.{uF, uV} T n k π i (a i) (b i))
  change inducedEval (E' f') g = L (inducedEval (E f) g)
  apply segmentTensor_eq_of_eval_eq T n k π b t
  intro d hd
  let x := (C₀).leviEmbedding F.Carrier d * (g : GeneralLinear N₀ F.Carrier)
  have hx : x ∈ maximalCompact T N₀ := (maximalCompact T N₀).mul_mem
    ((BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff C₀ d).mpr hd) g.property
  have hn (i : Fin m) : T.determinantNorm ((C₀).size i) (d i) = 1 :=
    determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (d i) (hd i)
  have hL : (segmentTensorAtLevi T n k π b t d).comp L =
      segmentTensorAtLevi T n k π a t d := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    let M (i : Fin m) := segmentLocalFlat.{uF, uV} T n k π i (a i) (b i)
    let v' (i : Fin m) : segmentInnerBlocks T n k π b i := M i (v i)
    have h' (i : Fin m) :
        inducedEval (B := S₀ i) (π := D₀ i) (s := b i) (v' i) (d i) =
          inducedEval (B := S₀ i) (π := D₀ i) (s := a i) (v i) (d i) :=
      congrFun (compactRestriction_extendParameter (B := S₀ i) (π := D₀ i) (v i) (b i))
        ⟨d i, hd i⟩
    exact (congrArg (segmentTensorAtLevi T n k π b t d : _ → _)
      (PiTensorProduct.map_tprod M v)).trans
      ((segmentTensorAtLevi_tprod.{uF, uV} T n k π b t d hn v').trans
        ((congrArg ((segmentTensorRegroup T n k π).symm : _ → _)
          (congrArg (PiTensorProduct.tprod ℂ) (funext h'))).trans
          (segmentTensorAtLevi_tprod.{uF, uV} T n k π a t d hn v).symm))
  have ha := (segmentInductionStages_symm_eval T n k π a t (E f) x).trans
    (segmentTensorAtLevi_eval T n k π a t (E f) d g hn)
  have hb := (segmentInductionStages_symm_eval T n k π b t (E' f') x).trans
    (segmentTensorAtLevi_eval T n k π b t (E' f') d g hn)
  rw [E.symm_apply_apply] at ha
  rw [E'.symm_apply_apply] at hb
  calc
    _ = inducedEval f' x := hb.symm
    _ = inducedEval f x :=
      congrFun (compactRestriction_extendParameter f (segmentParametersWithOffsets k b t)) ⟨x, hx⟩
    _ = segmentTensorAtLevi T n k π a t d (inducedEval (E f) g) := ha
    _ = _ := (LinearMap.congr_fun hL (inducedEval (E f) g)).symm

end Langlands.NormalizedIntertwining

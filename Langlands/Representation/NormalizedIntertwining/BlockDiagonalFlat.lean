import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.Parabolic.RefinedInductionTensorProof
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.BaseChange.TwistedVanDijk.Groups

/-!
# Compact restrictions in stages under variation of the inner parameters

Changing the inner parameters while keeping the compact restriction of a section of the
flattened induction fixed extends every inner section with its compact restriction fixed. See
the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g))

private theorem refinedFunctions_eq_of_compactEval_eq' {N' : ℕ} (C : BlockShape N')
    (R : BlockRefinement C) (A : RefinedInductionTensor.Factors.{uF, uV} F T C R)
    {z z' : RefinedInductionTensor.RefinedFunctions F T C R A}
    (h : letI := T.topology
      ∀ b : C.Levi F.Carrier, (∀ i, b i ∈ maximalCompact T (C.size i)) →
      Induction.eval _ _ z b = Induction.eval _ _ z' b) :
    z = z' := by
  let := T.topology
  let μ := RefinedInductionTensor.normalizedRefinedInducingRepresentation F T C R A
  let P := refinedParabolic F.Carrier C R
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext P μ
  intro b
  choose q hq x₀ hx he using fun i : Fin C.length =>
    exists_parabolic_mul_maximalCompact T (R i) (b i)
  let q' : P := ⟨q, (mem_refinedParabolic F.Carrier C R q).mpr hq⟩
  let x : C.Levi F.Carrier := x₀
  have hb : b = (q' : C.Levi F.Carrier) * x := funext he
  rw [hb, Induction.eval_covariant, Induction.eval_covariant, h x hx]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- The product of the inner maximal compact subgroups separates the inner tensors. -/
theorem stagesTensor_eq_of_eval_eq (u : ∀ g, Fin (S g).length → ℂ)
    {z z' : BlockTensor T B (innerBlocks T B S δ u)}
    (h : ∀ b : B.Levi F.Carrier, (∀ g, b g ∈ maximalCompact T (B.size g)) →
      stagesTensorEvaluation T B S δ u b z = stagesTensorEvaluation T B S δ u b z') :
    z = z' := by
  let := T.topology
  let A (g : Fin B.length) := FiniteTensor.externalSmoothObject
    (twistedBlocks T (S g) (δ g) (u g))
  let E := (refinedInductionTensor.{uF, uV} p F T N B S A).some
  let μ := RefinedInductionTensor.normalizedRefinedInducingRepresentation F T B S A
  let P := refinedParabolic F.Carrier B S
  let R := Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
  let e : BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ]
      RefinedInductionTensor.RefinedFunctions F T B S A :=
    E.val.symm.toLinearEquiv.toLinearMap
  let ev (b : B.Levi F.Carrier) :=
    Induction.FiniteProductTensorBijective.evalLinear P μ b
  have hK (b : B.Levi F.Carrier) :
      R.toLinearMap.comp ((ev b).comp e) = stagesTensorEvaluation T B S δ u b := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change R (Induction.eval P μ (E.val.symm (PiTensorProduct.tprod ℂ v)) b) = _
    exact (congrArg (R : _ → _) (E.property v b)).trans
      (stagesTensorEvaluation_tprod T B S δ u b v).symm
  apply E.val.symm.injective
  refine refinedFunctions_eq_of_compactEval_eq' T B S A (fun b hb => R.injective ?_)
  let h₀ := LinearMap.congr_fun (hK b)
  exact (h₀ z).trans ((h b hb).trans (h₀ z').symm)

/-- Extend an inner section with its compact restriction fixed. -/
def innerFlat (u u₀ : ∀ g, Fin (S g).length → ℂ) (g : Fin B.length) :
    (innerBlocks T B S δ u g : Type (max uF uV)) →ₗ[ℂ]
      (innerBlocks T B S δ u₀ g : Type (max uF uV)) :=
  (extendParameterEquiv (T := T) (B := S g) (δ g) (u g) (u₀ g)).toLinearMap

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- In the compact picture, changing the fine parameters extends every inner section with its
own compact restriction fixed. -/
theorem coarseStages_symm_extendParameter (u u₀ : ∀ g, Fin (S g).length → ℂ)
    (f : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) (flatParameter B S u))
    (k : maximalCompact T N) :
    inducedEval ((coarseStagesEquiv T B S δ u₀).symm (extendParameter f (flatParameter B S u₀)))
        (k : GeneralLinear N F.Carrier) =
      PiTensorProduct.map (fun g => innerFlat T B S δ u u₀ g)
        (inducedEval ((coarseStagesEquiv T B S δ u).symm f) (k : GeneralLinear N F.Carrier)) := by
  let := T.topology
  let := T.valuativeRel
  let f' := extendParameter f (flatParameter B S u₀)
  let L : BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ] BlockTensor T B (innerBlocks T B S δ u₀) :=
    PiTensorProduct.map (fun g => innerFlat T B S δ u u₀ g)
  apply stagesTensor_eq_of_eval_eq T B S δ u₀
  intro d hd
  let x := B.leviEmbedding F.Carrier d * (k : GeneralLinear N F.Carrier)
  have hx : x ∈ maximalCompact T N := (maximalCompact T N).mul_mem
    ((BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff B d).mpr hd) k.property
  have hn (g : Fin B.length) : T.determinantNorm (B.size g) (d g) = 1 :=
    determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (d g) (hd g)
  have hL : (stagesTensorEvaluation T B S δ u₀ d).comp L = stagesTensorEvaluation T B S δ u d := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    let v' (g : Fin B.length) : innerBlocks T B S δ u₀ g := innerFlat T B S δ u u₀ g (v g)
    have h' (g : Fin B.length) :
        inducedEval (T := T) (B := S g) (π := δ g) (s := u₀ g) (v' g) (d g) =
          inducedEval (T := T) (B := S g) (π := δ g) (s := u g) (v g) (d g) :=
      congrFun (compactRestriction_extendParameter (B := S g) (π := δ g) (v g) (u₀ g)) ⟨d g, hd g⟩
    exact (congrArg (stagesTensorEvaluation T B S δ u₀ d : _ → _)
      (PiTensorProduct.map_tprod (fun g => innerFlat T B S δ u u₀ g) v)).trans
      ((stagesTensorEvaluation_tprod T B S δ u₀ d v').trans
        ((congrArg (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV)))
          (congrArg (PiTensorProduct.tprod ℂ) (funext h'))).trans
          (stagesTensorEvaluation_tprod T B S δ u d v).symm))
  have ha := coarseStages_eval_levi T B S δ u ((coarseStagesEquiv T B S δ u).symm f) d hn k
  have hb := coarseStages_eval_levi T B S δ u₀ ((coarseStagesEquiv T B S δ u₀).symm f') d hn k
  rw [Representation.Equiv.apply_symm_apply] at ha hb
  calc
    _ = inducedEval f' x := hb.symm
    _ = inducedEval f x := congrFun (compactRestriction_extendParameter f (flatParameter B S u₀)) ⟨x, hx⟩
    _ = stagesTensorEvaluation T B S δ u d (inducedEval ((coarseStagesEquiv T B S δ u).symm f) k) := ha
    _ = _ := (LinearMap.congr_fun hL _).symm

end Langlands.NormalizedIntertwining

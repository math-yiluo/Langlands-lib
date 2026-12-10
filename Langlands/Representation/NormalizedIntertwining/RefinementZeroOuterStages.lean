import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.NormalizedIntertwining.RefinementIntegralComparison
import Langlands.Representation.NormalizedIntertwining.RefinementTargetCast

/-! # Refinement in stages at zero outer parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric MeasureTheory Parabolic

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape N) (S : BlockRefinement B)
  (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "u" => (fun i j => (v i j : ℂ))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Y" => innerBlocks T B S δ u

variable (q : letI := T.topology; ∀ i, (π i).representation.Equiv (Y i).representation)

/-- The refinement isomorphisms associated to identifications with the inner
complex-parameter models at real exponents. -/
def refinementIsoOfStages :
    ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i) :=
  letI := T.topology
  fun i => SmoothRep.mkIso ((q i).trans (yEquiv T (S i) (δ i) (v i)).symm)

set_option maxHeartbeats 2000000 in
private theorem refinementCoefficientEval_ofStages (x : BlockTensor T B π) :
    letI := T.topology
    refinementCoefficientEval T B S π δ v (refinementIsoOfStages T B S π δ v q) x =
      flattenInnerEvaluation T B S (fun i => twistedBlocks T (S i) (δ i) (u i)) 1
        (PiTensorProduct.map (fun i => (q i).toLinearEquiv.toLinearMap) x) := by
  let := T.topology
  let C := fun i => twistedBlocks T (S i) (δ i) (u i)
  let e := refinementIsoOfStages T B S π δ v q
  suffices h : refinementCoefficientEval T B S π δ v e =
      (flattenInnerEvaluation T B S C 1).comp
        (PiTensorProduct.map (fun i => (q i).toLinearEquiv.toLinearMap)) from
    DFunLike.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro z
  change refinementCoefficientEval T B S π δ v e (PiTensorProduct.tprod ℂ z) =
    flattenInnerEvaluation T B S C 1
      (PiTensorProduct.map (fun i => (q i).toLinearEquiv.toLinearMap) (PiTensorProduct.tprod ℂ z))
  let evalInner (i : Fin B.length) :=
    letI := T.generalLinearTopologicalGroup (B.size i)
    Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus (S i))
        (((S i).blockTensor (fun j => (C i j).representation)).comp
          ((S i).leviProjection F.Carrier))) 1
  let R := flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))
  have hEval : (fun i => blockRefinementEval T B S π δ v e i (z i)) =
      (fun i => evalInner i (q i (z i))) := by
    funext i
    let a := (yEquiv T (S i) (δ i) (v i)).symm (q i (z i))
    have he := yEquiv_eval T (S i) (δ i) (v i) a 1
    dsimp only [a] at he
    rw [Representation.Equiv.apply_symm_apply] at he
    exact he.symm
  rw [PiTensorProduct.map_tprod]
  change R (PiTensorProduct.map (blockRefinementEval T B S π δ v e) (PiTensorProduct.tprod ℂ z)) =
    R (PiTensorProduct.map evalInner (PiTensorProduct.tprod ℂ (fun i => q i (z i))))
  rw [PiTensorProduct.map_tprod (blockRefinementEval T B S π δ v e)]
  have hm := PiTensorProduct.map_tprod evalInner (fun i => q i (z i))
  exact (congrArg (fun y => R (PiTensorProduct.tprod ℂ y)) hEval).trans
    (congrArg (fun y => R y) hm.symm)

set_option maxHeartbeats 2000000 in
/-- At zero outer parameters, refinement agrees with coarse-stage flattening
after applying the chosen inner equivalences to the outer tensor. -/
theorem refinementSourceEquiv_zero_heq_coarseStages (f : induced T B π 0) :
    letI := T.topology
    HEq (refinementSourceEquiv T B S π δ v 0 (refinementIsoOfStages T B S π δ v q) f)
      (coarseStagesEquiv T B S δ u
        (inducedBlockMap (B := B) (π := π) (π' := Y) (fun i => (q i).toIntertwiningMap) 0 f)) := by
  let := T.topology
  let e := refinementIsoOfStages T B S π δ v q
  let D := B.flatten S
  let ρ := flattenedSmoothFamily F T B S δ
  have ht : refinedParameter B S v 0 = flatParameter B S u := by
    funext j
    exact zero_add _
  let f' := refinementSourceEquiv T B S π δ v 0 e f
  let E := inducedCast T (rfl : D = D) (ρ := ρ) (τ := ρ) HEq.rfl (heq_of_eq ht)
  have hE := inducedCast_heq T (rfl : D = D) (ρ := ρ) (τ' := ρ) HEq.rfl (heq_of_eq ht) f'
  refine hE.symm.trans (heq_of_eq ?_)
  apply induced_ext
  intro g
  change inducedEval (E (refinementSourceEquiv T B S π δ v 0 e f)) g = _
  rw [inducedCast_eval]
  change inducedEval (refinementSourceEquiv T B S π δ v 0 e f) g = _
  rw [refinementSourceEquiv_eval, coarseStagesEquiv_eval, inducedEval_inducedBlockMap]
  exact refinementCoefficientEval_ofStages T B S π δ v q (inducedEval f g)

variable (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
/-- The target refinement at zero outer parameters is the flattening of the
permuted coarse stages, with the permuted inner equivalences. -/
theorem refinementTargetEquiv_zero_heq_coarseStages
    (f : induced T Bσ (permutedBlocks σ π) (permutedParameter σ 0)) :
    letI := T.topology
    HEq (refinementTargetEquiv T B S σ π δ v 0 (refinementIsoOfStages T B S π δ v q) f)
      (coarseStagesEquiv T Bσ Sσ (fun i => δ (σ⁻¹ i)) (fun i j => (v (σ⁻¹ i) j : ℂ))
        (inducedBlockMap (B := Bσ) (π := permutedBlocks σ π) (π' := permutedBlocks σ Y)
          (fun i => (q (σ⁻¹ i)).toIntertwiningMap) 0 f)) := by
  let := T.topology
  rw [refinementTargetEquiv_eq_inducedCast]
  have h := refinementSourceEquiv_zero_heq_coarseStages T Bσ Sσ (permutedBlocks σ π)
    (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (fun i => q (σ⁻¹ i)) f
  let f' := refinementSourceEquiv T Bσ Sσ (permutedBlocks σ π)
    (fun i => δ (σ⁻¹ i)) (fun i => v (σ⁻¹ i)) (permutedParameter σ 0)
    (fun i => refinementIsoOfStages T B S π δ v q (σ⁻¹ i)) f
  have hc := inducedCast_heq T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq B S σ T δ) (permutedFlatten_parameter_heq B S σ v 0) f'
  have h' : HEq f' _ := h
  exact hc.trans h'

local notation "D" => B.flatten S
local notation "ρ" => flattenedSmoothFamily F T B S δ
local notation "τ" => refinedPermutation B S σ

set_option maxHeartbeats 1500000 in
/-- Conjugating a convergent fine integral by the refinement equivalences
supplies the coarse integral and its pointwise comparison. -/
theorem exists_intertwiningIntegral_of_refinement
    [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) (s : Fin B.length → ℂ)
    (A' : InducedMap T D ρ (refinedParameter B S v s) (permutedBlocks τ ρ)
      (permutedParameter τ (refinedParameter B S v s))) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
      (∀ i, (π i).IsAdmissible) →
      ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)),
        IsIntertwiningIntegral («T» := T) (B := D) μ τ ρ (refinedParameter B S v s) A' →
        ∃ A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s),
          IsIntertwiningIntegral («T» := T) (B := B) μ σ π s A ∧
          ∀ f, A' (refinementSourceEquiv T B S π δ v s e f) =
            refinementTargetEquiv T B S σ π δ v s e (A f) := by
  let := T.topology
  intro _ _ hπ e hA'
  let E := refinementSourceEquiv T B S π δ v s e
  let E' := refinementTargetEquiv T B S σ π δ v s e
  let A := E'.symm.toIntertwiningMap.comp (A'.comp E.toIntertwiningMap)
  have hA (f : induced T B π s) : A' (E f) = E' (A f) :=
    (E'.apply_symm_apply _).symm
  exact ⟨A, isIntertwiningIntegral_of_refinement T B σ S π δ v s μ A A' hπ e hA hA', hA⟩

end Langlands.NormalizedIntertwining

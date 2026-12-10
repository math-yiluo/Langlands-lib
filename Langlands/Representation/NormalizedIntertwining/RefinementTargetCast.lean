import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.NormalizedIntertwining.RefinementTargetEquiv

/-!
# The target equivalence of a refinement as a cast

`refinementTargetEquiv` refines the induction for a permuted coarse datum and transports the
result to the permuted refined datum. This module identifies the transport with `inducedCast`
along the same equalities, so that the target equivalence is `inducedCast` after
`refinementSourceEquiv` for the permuted coarse datum.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}
  (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
local notation "τ" => refinedPermutation B S σ

variable (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ

set_option maxHeartbeats 1000000 in
theorem permutedFlatten_coefficient_reindex_cast :
    let V := fun i j => (δ i j : Type uV)
    let Vσ := fun i j => V (σ⁻¹ i) j
    ∀ x : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (V i)),
      blockTensorCast T (permutedShape_flatten B S σ) (permutedFlatten_family_heq B S σ T δ)
        (Parabolic.flattenCoefficientTensor Bσ Sσ Vσ
          (PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ x)) =
      PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
        (Parabolic.flattenCoefficientTensor B S V x) := by
  intro V Vσ x
  let A := Parabolic.flattenCoefficientTensor B S V
  let C := Parabolic.flattenCoefficientTensor Bσ Sσ Vσ
  let L := blockTensorCast T (permutedShape_flatten B S σ) (permutedFlatten_family_heq B S σ T δ)
  let Q := PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ
  let M := PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length)
    (fun q => V q.1 q.2)
  change L (C (Q x)) = M (A x)
  obtain ⟨y, rfl⟩ := R.surjective x
  suffices h : (L.toLinearMap.comp (C.toLinearMap.comp Q.toLinearMap)).comp R.toLinearMap =
      (M.toLinearMap.comp A.toLinearMap).comp R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change L (C (Q (R (PiTensorProduct.tprod ℂ x)))) =
    M (A (R (PiTensorProduct.tprod ℂ x)))
  simp only [R, FiniteTensor.sigmaRegroupLinearEquiv_tprod, Q, PiTensorProduct.reindex_tprod,
    A, Parabolic.flattenCoefficientTensor_tprod]
  have hC := Parabolic.flattenCoefficientTensor_tprod Bσ Sσ Vσ (fun i j => x ⟨σ⁻¹ i, j⟩)
  have hM := PiTensorProduct.reindex_tprod τ (R := ℂ) (s := fun k => (δD k : Type uV))
    (fun k => x ((B.flattenBlockEquiv S).symm k))
  refine (congrArg L hC).trans (?_ : _ = M _)
  refine (blockTensorCast_tprod T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq B S σ T δ) _ _ ?_).trans hM.symm
  intro k j hkj
  obtain rfl : j = Fin.cast (permutedFlatten_length B S σ) k := Fin.ext hkj.symm
  have hx {i j : (i : Fin B.length) × Fin (S i).length} (h : i = j) :
      HEq (x i) (x j) := by
    cases h
    rfl
  exact hx (permutedFlatten_index_match B S σ k).symm

/-- The target coefficient map is the cast of the coefficient map of the permuted coarse
datum. -/
theorem refinementTargetCoefficientEval_eq_cast :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) (y : BlockTensor T Bσ
      (permutedBlocks σ π)),
      refinementTargetCoefficientEval T B S σ π δ v e y =
        blockTensorCast T (permutedShape_flatten B S σ) (permutedFlatten_family_heq B S σ T δ)
          (refinementCoefficientEval T Bσ Sσ (permutedBlocks σ π) (fun i => δ (σ⁻¹ i))
            (fun i => v (σ⁻¹ i)) (fun i => e (σ⁻¹ i)) y) := by
  let := T.topology
  intro e y
  obtain ⟨x, rfl⟩ := (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ).surjective y
  rw [refinementTargetCoefficientEval_reindex]
  let V := fun i j => (δ i j : Type uV)
  let E := blockRefinementEval T B S π δ v e
  let Eσ := blockRefinementEval T Bσ Sσ (permutedBlocks σ π) (fun i => δ (σ⁻¹ i))
    (fun i => v (σ⁻¹ i)) (fun i => e (σ⁻¹ i))
  change _ = blockTensorCast T (permutedShape_flatten B S σ) (permutedFlatten_family_heq B S σ T δ)
    (Parabolic.flattenCoefficientTensor Bσ Sσ (fun i j => V (σ⁻¹ i) j)
      (PiTensorProduct.map Eσ (PiTensorProduct.reindex ℂ _ σ x)))
  have hQ : PiTensorProduct.map Eσ
        (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ x) =
      PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ (PiTensorProduct.map E x) :=
    PiTensorProduct.map_reindex E σ x
  rw [hQ]
  exact (permutedFlatten_coefficient_reindex_cast T B S σ δ (PiTensorProduct.map E x)).symm

/-- The target equivalence is the cast of the source equivalence of the permuted coarse
datum. -/
theorem refinementTargetEquiv_eq_inducedCast (s : Fin B.length → ℂ) :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (f : induced T Bσ (permutedBlocks σ π) (permutedParameter σ s)),
      refinementTargetEquiv T B S σ π δ v s e f =
        inducedCast T (permutedShape_flatten B S σ) (permutedFlatten_family_heq B S σ T δ)
          (permutedFlatten_parameter_heq B S σ v s)
          (refinementSourceEquiv T Bσ Sσ (permutedBlocks σ π) (fun i => δ (σ⁻¹ i))
            (fun i => v (σ⁻¹ i)) (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f) := by
  let := T.topology
  intro e f
  apply induced_ext
  intro g
  rw [refinementTargetEquiv_eval, inducedCast_eval, refinementSourceEquiv_eval]
  exact refinementTargetCoefficientEval_eq_cast T B S σ π δ v e _

end Langlands.NormalizedIntertwining

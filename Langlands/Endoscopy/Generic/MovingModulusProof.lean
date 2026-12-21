import Langlands.Endoscopy.Generic.MovingModulus
import Mathlib.Tactic.Ring

/-! # The determinant at minus one and its Haar character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Polynomial Metric HarmonicAnalysis
open scoped Pointwise ENNReal
universe f k m

namespace MovingModulus
variable {F : Type f} [NontriviallyNormedField F]
  {M : Type m} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]

private theorem det_norm (K : Type k) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    [NormedAlgebra F K] (D : M →ₗ[F] M)
    (hs : ∀ z : K, aeval z D.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖) :
    ‖(1 + D).det‖ = ‖(2 : F)‖ ^ Module.finrank F M := by
  have h := IsAlgClosed.splits (D.charpoly.map (algebraMap F K))
  have hc : (D.charpoly.aroots K).card = Module.finrank F M := by
    rw [aroots, ← h.natDegree_eq_card_roots, natDegree_map, LinearMap.charpoly_natDegree]
  have hz (z : K) (hz : z ∈ D.charpoly.aroots K) : ‖-1 - z‖ = ‖(2 : K)‖ := by
    have hlt := hs z (mem_aroots'.mp hz).2
    rw [show -1 - z = -((z - 1) + 2) by ring, norm_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  have he : ‖D.charpoly.eval (-1)‖ = ‖(2 : F)‖ ^ Module.finrank F M := by
    rw [← norm_algebraMap' K (D.charpoly.eval (-1)),
      ← aeval_algebraMap_apply_eq_algebraMap_eval,
      h.aeval_eq_prod_aroots_of_monic (LinearMap.charpoly_monic D), map_neg, map_one,
      Multiset.norm_prod_map, Multiset.map_congr rfl hz, Multiset.map_const',
      Multiset.prod_replicate, hc, ← norm_algebraMap' K (2 : F), map_ofNat]
  rw [LinearMap.eval_charpoly, map_neg, map_one,
    show (-1 : M →ₗ[F] M) - D = (-1 : F) • (1 + D) by simp [sub_eq_add_neg, add_comm],
    LinearMap.det_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at he
  exact he

variable [ProperSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]

private theorem scalar {a : Fˣ} (ha : ‖(a : F)‖ = 1) : distribHaarChar F a = 1 := by
  borelize F
  let μ : Measure F := addHaar
  let B := closedBall (0 : F) 1
  have h0 : μ B ≠ 0 := (measure_pos_of_mem_nhds μ (closedBall_mem_nhds _ one_pos)).ne'
  have ht : μ B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) h0 ht (r := 1) ?_
  have hB : (a • B : Set F) = B := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def, smul_eq_mul]
    simp [B, mem_closedBall, norm_mul, Units.val_inv_eq_inv_val, ha]
  rw [hB, ENNReal.coe_one, one_mul]

omit [ProperSpace F] in
private theorem linear [ProperSpace M] [MeasurableSpace M] [BorelSpace M]
    (C : M ≃L[F] M) : addEquivAddHaarChar C.toContinuousAddEquiv =
      distribHaarChar F (LinearEquiv.det C.toLinearEquiv) := by
  let μ : Measure M := addHaar
  let B := closedBall (0 : M) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hp : 0 < μ B := measure_pos_of_mem_nhds μ (closedBall_mem_nhds _ one_pos)
  let e := C.toContinuousAddEquiv
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hc := congrArg (fun ν : Measure M => ν B) (addEquivAddHaarChar_smul_eq_comap μ e)
  change (addEquivAddHaarChar e • μ) B = (μ.comap e) B at hc
  rw [hm.comap_apply, Measure.smul_apply] at hc
  let T := C.toLinearEquiv
  have : IsModuleTopology F M := isModuleTopologyOfFiniteDimensional
  have hd := congrArg (fun ν : Measure M => ν B) (map_linearEquiv_addHaar μ T.symm)
  have hs : Continuous T.symm := C.symm.continuous
  change μ.map T.symm B = (_ • μ) B at hd
  rw [Measure.map_apply hs.measurable hB.measurableSet, LinearEquiv.det_symm, map_inv,
    show (distribHaarChar F (LinearEquiv.det T)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det T) by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, inv_mul_cancel, map_one], Measure.smul_apply,
    show T.symm ⁻¹' B = T '' B from (T.toEquiv.image_eq_preimage_symm B).symm] at hd
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj hp.ne' hB.measure_lt_top.ne).mp (hc.trans hd))

end MovingModulus

open MovingModulus in
theorem movingModulus : MovingModulusStatement.{f,k,m} := by
  intro F _ _ _ _ _ K _ _ _ _ M _ _ _ _ _ _ D hs
  have hn := det_norm K D hs
  have hu : IsUnit (1 + D).det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp
    (hn.symm ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr (two_ne_zero : (2 : F) ≠ 0))))
  let C := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  refine ⟨C, ?_, ?_⟩
  · intro x
    change LinearMap.equivOfIsUnitDet hu x - x = D x
    simp
  rw [linear, ← map_pow]
  let a := LinearEquiv.det C.toLinearEquiv
  let b := (Units.mk0 (2 : F) two_ne_zero) ^ Module.finrank F M
  have hn' : ‖(a : F)‖ = ‖(b : F)‖ := by
    change ‖(LinearEquiv.det (LinearMap.equivOfIsUnitDet hu) : F)‖ = _
    rw [LinearEquiv.coe_det, LinearMap.coe_equivOfIsUnitDet, hn]
    simp [b, norm_pow]
  have h : ‖((a * b⁻¹ : Fˣ) : F)‖ = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hn',
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr b.ne_zero)]
  calc
    distribHaarChar F a = distribHaarChar F (a * b⁻¹ * b) := by rw [inv_mul_cancel_right]
    _ = distribHaarChar F b := by rw [map_mul, scalar h, one_mul]

end Langlands.Endoscopy.Generic

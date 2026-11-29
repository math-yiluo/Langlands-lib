import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Star

/-! # Evaluation at the identity on a finite translation space -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

section Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [Group K] [IsTopologicalGroup K] [ν.IsHaarMeasure] in
private theorem integral_norm_sq_continuousMap (f : C(K, ℂ)) :
    ∫ k, ‖f k‖ ^ 2 ∂ν = ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp]
  have hs (z : ℂ) : z * (starRingEnd ℂ) z = @RCLike.ofReal ℂ _ (‖z‖ ^ 2) := by
    rw [RCLike.ofReal_pow]
    exact RCLike.mul_conj z
  simp_rw [hs, integral_ofReal, RCLike.ofReal_re]

/-- In a finite-dimensional space of continuous functions stable under left translations
and conjugation, evaluation at the identity is integration against a weight in the same
space. The weight's `L¹` norm is at most one plus the dimension. -/
theorem exists_reproducingWeight_of_leftTranslations
    (V : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ V]
    (hleft : ∀ (a : K) (f : V), f.val.comp ⟨fun k => a * k, continuous_const.mul continuous_id⟩ ∈ V)
    (hstar : ∀ f : V, star f.val ∈ V) :
    ∃ w : V, (∀ f : V, ∫ k, w.val k * f.val k ∂ν = f.val 1) ∧
      (∫ k, ‖w.val k‖ ∂ν) ≤ (Module.finrank ℂ V : ℝ) + 1 := by
  let L : V →ₗ[ℂ] Lp ℂ 2 ν := (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp V.subtype
  let W := L.range
  let e := LinearEquiv.ofInjective L ((ContinuousMap.toLp_injective ν).comp Subtype.val_injective)
  let : FiniteDimensional ℂ W := Module.Finite.of_surjective e.toLinearMap e.surjective
  let q (a : K) : W →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ a).comp
    (V.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hq (a : K) (x : W) : q a x = (e.symm x).val a := rfl
  have hE (x : W) : (x : Lp ℂ 2 ν) = ContinuousMap.toLp 2 ν ℂ (e.symm x).val := by
    exact congrArg Subtype.val (e.apply_symm_apply x).symm
  let shift (a : K) (x : W) : W := e ⟨(e.symm x).val.comp
    ⟨fun k => a * k, continuous_const.mul continuous_id⟩, hleft a (e.symm x)⟩
  have hshift (a k : K) (x : W) : q k (shift a x) = q (a * k) x := by
    simp only [hq, shift, LinearEquiv.symm_apply_apply, ContinuousMap.comp_apply]
    rfl
  have hshiftNorm (a : K) (x : W) : ‖shift a x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(shift a x : Lp ℂ 2 ν)‖ ^ 2 = ‖(x : Lp ℂ 2 ν)‖ ^ 2
    rw [hE (shift a x), hE x, ← integral_norm_sq_continuousMap, ← integral_norm_sq_continuousMap]
    simp only [shift, LinearEquiv.symm_apply_apply, ContinuousMap.comp_apply]
    exact integral_mul_left_eq_self (fun k => ‖(e.symm x).val k‖ ^ 2) a
  have hconstant (a : K) : ‖q a‖ = ‖q 1‖ := by
    apply le_antisymm
    · refine (q a).opNorm_le_bound (norm_nonneg (q 1)) fun x => ?_
      have he := hshift a 1 x
      rw [mul_one] at he
      rw [← he, ← hshiftNorm a x]
      exact (q 1).le_opNorm _
    · refine (q 1).opNorm_le_bound (norm_nonneg (q a)) fun x => ?_
      have he := hshift a⁻¹ a x
      rw [inv_mul_cancel] at he
      rw [← he, ← hshiftNorm a⁻¹ x]
      exact (q a).le_opNorm _
  let v (a : K) : W := (InnerProductSpace.toDual ℂ W).symm (q a)
  let b := stdOrthonormalBasis ℂ W
  have hva (a : K) : ‖v a‖ = ‖q a‖ := (InnerProductSpace.toDual ℂ W).symm.norm_map _
  have hdiag (a : K) : ∑ i, ‖(e.symm (b i)).val a‖ ^ 2 = ‖q 1‖ ^ 2 := by
    simp only [← hq, ← InnerProductSpace.toDual_symm_apply]
    rw [b.sum_sq_norm_inner_left]
    change ‖v a‖ ^ 2 = ‖q 1‖ ^ 2
    rw [hva, hconstant]
  have hterm (i : Fin (Module.finrank ℂ W)) : ∫ a, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν = 1 := by
    rw [integral_norm_sq_continuousMap, ← hE (b i)]
    change ‖b i‖ ^ 2 = 1
    rw [b.orthonormal.norm_eq_one, one_pow]
  have hν (a : C(K, ℂ)) : Integrable (fun k => ‖a k‖ ^ 2) ν :=
    (a.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDim : ‖q 1‖ ^ 2 = Module.finrank ℂ W := calc
    ‖q 1‖ ^ 2 = ∫ _ : K, ‖q 1‖ ^ 2 ∂ν := by simp
    _ = ∫ a, ∑ i, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν := by simp_rw [hdiag]
    _ = ∑ i, ∫ a, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν := integral_finsetSum _ fun i _ => hν _
    _ = _ := by simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let w : V := ⟨star (e.symm (v 1)).val, hstar (e.symm (v 1))⟩
  refine ⟨w, fun f => ?_, ?_⟩
  · calc
      ∫ k, w.val k * f.val k ∂ν =
          ⟪ContinuousMap.toLp 2 ν ℂ (e.symm (v 1)).val, ContinuousMap.toLp 2 ν ℂ f.val⟫_ℂ := by
        rw [ContinuousMap.inner_toLp]
        simp only [w, ContinuousMap.star_apply, starRingEnd_apply, mul_comm]
      _ = ⟪v 1, e f⟫_ℂ := by rw [← hE]; rfl
      _ = f.val 1 := by rw [InnerProductSpace.toDual_symm_apply, hq, e.symm_apply_apply]
  · have hent : (∫ k, ‖w.val k‖ ^ 2 ∂ν) = Module.finrank ℂ W := by
      simp only [w, ContinuousMap.star_apply, norm_star]
      rw [integral_norm_sq_continuousMap, ← hE (v 1)]
      exact (congrArg (· ^ 2) (hva 1)).trans hDim
    have heq : Module.finrank ℂ W = Module.finrank ℂ V := e.finrank_eq.symm
    rw [← heq, ← hent]
    calc
      ∫ k, ‖w.val k‖ ∂ν ≤ ∫ k, ‖w.val k‖ ^ 2 + 1 ∂ν :=
        integral_mono (w.val.continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((hν w.val).add (integrable_const 1))
          (fun k => by nlinarith [sq_nonneg (‖w.val k‖ - 1)])
      _ = _ := by rw [integral_add (hν w.val) (integrable_const 1)]; simp

end Compact

end Langlands.Analysis

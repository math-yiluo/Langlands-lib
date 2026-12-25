import Langlands.Stabilization.Descent.SplittingTransfer
import Mathlib.Algebra.Module.BigOperators

/-! # Transfer before or after contracting the split coefficients -/

namespace Langlands.Stabilization.Descent

open scoped TensorProduct Classical

universe u v

/-- The action on a class supported at a single point. -/
theorem splittingPush_single {X Y : Type*} {D A : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup A] [Module ℂ A]
    (p : X → Y) (T : D →ₗ[ℂ] A) (x : X) (d : D) :
    splittingPush p T (Finsupp.single x d) = Finsupp.single (p x) (T d) := by
  rw [splittingPush, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply]

/-- Contraction on a single decomposable summand. -/
theorem splittingContract_tmul {U V A : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
    (r : U →ₗ[ℂ] ℂ) (I : V →ₗ[ℂ] A) (x : U) (y : V) :
    splittingContract r I (x ⊗ₜ[ℂ] y) = r x • I y := by
  rw [splittingContract, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

/-- The two sums agree for each fixed Levi after reindexing the classes and
extending the sum over data by zero at the ramified terms. -/
theorem splittingTransfer : SplittingTransferStatement.{u,v} := by
  intro M G J _ p good S _ a b M' G' q p' q' U V A U' V' A' r I T L σ I' H K D
    hclass hind hu hb hD
  rw [hD, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  by_cases hj : good j
  · rw [ite_eq_left hj]
    apply congrArg (a j • ·)
    have hmaps : (∑ s, b j s • (splittingPush (q' j s) (H j s)).comp
        (splittingPush (p' j s) (splittingContract (σ j s) (I' j s)))) =
        (splittingPush p (splittingContract r I)).comp
          (splittingPush (q j) (TensorProduct.map (T j) (L j))) := by
      apply Finsupp.lhom_ext'
      intro x
      apply TensorProduct.ext'
      intro k d
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, splittingPush_single, TensorProduct.map_tmul,
        splittingContract_tmul, map_smul]
      have hr := LinearMap.congr_fun (hu j hj) k
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hr
      rw [hr, Finset.sum_smul, ← Finsupp.lsingle_apply (R := ℂ) (p (q j x)), map_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hx : q' j s (p' j s x) = p (q j x) := congrFun (hclass j hj s) x
      have hd : H j s (I' j s d) = I (L j d) := LinearMap.congr_fun (hind j hj s) d
      rw [hx, hd, smul_assoc, map_smul, Finsupp.lsingle_apply]
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      using LinearMap.congr_fun hmaps (K j)
  · rw [ite_eq_right hj]
    have hmaps : (splittingPush p (splittingContract r I)).comp
        (splittingPush (q j) (TensorProduct.map (T j) (L j))) = 0 := by
      apply Finsupp.lhom_ext'
      intro x
      apply TensorProduct.ext'
      intro k d
      have hr : r (T j k) = 0 := LinearMap.congr_fun (hb j hj) k
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, splittingPush_single,
        TensorProduct.map_tmul, splittingContract_tmul, hr, zero_smul,
        Finsupp.single_zero, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply, hmaps, LinearMap.zero_apply, smul_zero]

end Langlands.Stabilization.Descent

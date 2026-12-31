import Langlands.Endoscopy.Tempered.KostantContractionStatement
import Langlands.Ngo.PrincipalBorelProof
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity

/-! # Descent of the contracting square action to the rational Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter
open GroupScheme.GmCoordinateAction
open scoped _root_.CategoryTheory.MonObj _root_.Topology

universe u v w i j

set_option maxHeartbeats 2400000 in
theorem kostantContraction : KostantContractionStatement.{u,v,w,i,j} := by
  intro F K _ _ _ _ _ G _ p hp
  let : Module F (Additive (lieKernel G K)) := Module.compHom _ (algebraMap F K)
  intro M _ V _ _ _ _ _ _ J α s hJ hα hs x y hx hy
  obtain ⟨P, hP⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  have hPJ (v : V) : P (J v) = v := DFunLike.congr_fun hP v
  let A (t : Fˣ) := adjoint G K
    (unitPoint (C := CommAlgCat.of (CommRingCat.of K) K) (Units.map (algebraMap F K) t) ≫
      (principalGm p).hom.hom)
  have grade (t : Fˣ) {d : ℤ} {z : Additive (lieKernel G K)} (hz : z ∈ principalGrade p d) :
      A t z = (((t ^ 2) ^ d : Fˣ) : F) • z := by
    have h := KostantSquare.grade hz (Units.map (algebraMap F K).toMonoidHom t)
    rw [TorusConjugation.lieKernelMapLinear_ofId_self, ← map_pow, ← map_zpow] at h
    exact h
  have hminus : principalMinus p ∈ principalGrade p (-1) := by
    unfold principalMinus
    split
    · next h => exact h.choose_spec.1
    · exact Submodule.zero_mem _
  have hcentral : J y - J x ∈ principalCentralizer p := by
    rw [hx]
    unfold InKostantSlice at hy
    rw [TorusConjugation.lieKernelMapLinear_ofId_self] at hy
    refine (Submodule.span_le.mpr ?_ : Submodule.span K _ ≤ principalCentralizer p) hy
    rintro _ ⟨z,hz,rfl⟩
    rw [TorusConjugation.lieKernelMapLinear_ofId_self]
    exact hz
  have hdecomp := (principalBorelDecomposition K G p hp).2.2.2.1
  rw [hdecomp] at hcentral
  let u (n : ℕ) := ((s : F) ^ 2) ^ n
  have ht : Tendsto (fun n => u n • P (A (s ^ n) (J y - J x))) atTop (𝓝 0) := by
    refine Submodule.iSup_induction _ (motive := fun z =>
      Tendsto (fun n => u n • P (A (s ^ n) z)) atTop (𝓝 0)) hcentral ?_ ?_ ?_
    · intro d z hz
      have hl := (hs.pow (d + 1)).smul_const (P z)
      rw [zero_pow (Nat.succ_ne_zero d), zero_smul] at hl
      refine hl.congr' (Eventually.of_forall fun n => ?_)
      dsimp only [u]
      rw [grade _ hz.1, zpow_natCast, map_smul, smul_smul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_right_comm (s : F) n 2,
        pow_succ']
    · simp only [map_zero, smul_zero]
      exact tendsto_const_nhds
    · intro z w hz hw
      simpa only [map_add, smul_add, add_zero] using hz.add hw
  have hfix (n : ℕ) : u n • P (A (s ^ n) (J x)) = x := by
    rw [hx, grade _ hminus, zpow_neg_one, map_smul, ← hx, hPJ, smul_smul]
    have h : u n = (((s ^ n) ^ 2 : Fˣ) : F) := by
      simp only [u, Units.val_pow_eq_pow_val, pow_right_comm (s : F) n 2]
    rw [h, Units.mul_inv, one_smul]
  have hlim : Tendsto (fun n : ℕ => (s ^ 2) ^ n • (α (s ^ n) • y)) atTop (𝓝 x) := by
    have H := ht.add_const x
    rw [zero_add] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    rw [map_sub, map_sub, smul_sub, hfix, sub_add_cancel]
    change u n • P (A (s ^ n) (J y)) = _
    rw [show A (s ^ n) (J y) = _ from (hα (s ^ n) y).symm, hPJ]
    simp only [u, Units.smul_def, Units.val_pow_eq_pow_val]
  refine ⟨hlim, ?_⟩
  intro I Z X χ b i₀ hyb hcover hinc
  obtain ⟨i,g,hg⟩ := hcover y hyb
  have hi : i = i₀ := by
    apply (hinc i).mp
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact ⟨(n,g * (α (s ^ n))⁻¹), by dsimp only; rw [mul_inv_rev, inv_inv, mul_smul, hg]⟩
  exact ⟨g⁻¹, hi ▸ hg⟩

end Langlands.Endoscopy.Tempered

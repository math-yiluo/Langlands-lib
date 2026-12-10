import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The determinant of a map commuting with an endomorphism without real eigenvalues -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Module

namespace Langlands

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

private theorem complexification_parts (z : ℂ ⊗[ℝ] E) :
    ∃ x y : E, z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    refine ⟨a.re • x, a.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [Complex.real_smul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨x₁, y₁, rfl⟩ := h₁
    obtain ⟨x₂, y₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, y₁ + y₂, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

private theorem complexification_eigenvalue_im_ne_zero (J : End ℝ E)
    (hJ : ∀ (r : ℝ) (x : E), J x = r • x → x = 0)
    (a : ℂ) (ha : End.HasEigenvalue (J.baseChange ℂ) a) : a.im ≠ 0 := by
  intro ha0
  obtain ⟨z, hz⟩ := ha.exists_hasEigenvector
  obtain ⟨x, y, hxy⟩ := complexification_parts z
  have h := hz.apply_eq_smul
  rw [hxy, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, smul_add,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one] at h
  let coeff (f : ℂ →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] E →ₗ[ℝ] E :=
    (TensorProduct.lid ℝ E).toLinearMap.comp (TensorProduct.map f LinearMap.id)
  have hcoeff (f : ℂ →ₗ[ℝ] ℝ) (t : ℂ) (v : E) : coeff f (t ⊗ₜ[ℝ] v) = f t • v := by
    simp [coeff]
  have hx : J x = a.re • x := by
    simpa [hcoeff, Complex.mul_re, ha0] using congrArg (coeff Complex.reLm) h
  have hy : J y = a.re • y := by
    simpa [hcoeff, Complex.mul_im, ha0] using congrArg (coeff Complex.imLm) h
  exact (End.hasEigenvector_iff.mp hz).2 (by simp [hxy, hJ a.re x hx, hJ a.re y hy])

variable [FiniteDimensional ℝ E]

/-- An invertible real endomorphism has positive determinant if it commutes with an
endomorphism whose complexification has no real eigenvalues. -/
theorem det_pos_of_commute_no_real_eigenvalue (U J : End ℝ E)
    (hU : LinearMap.det U ≠ 0) (hUJ : Commute U J)
    (hJ : ∀ (r : ℝ) (x : E), J x = r • x → x = 0) :
    0 < LinearMap.det U := by
  classical
  let F (z : ℂ) : End ℝ E := U + z.re • 1 + z.im • J
  let Uc : End ℂ (ℂ ⊗[ℝ] E) := U.baseChange ℂ
  let Jc : End ℂ (ℂ ⊗[ℝ] E) := J.baseChange ℂ
  let locate (ab : ℂ × ℂ) : ℂ :=
    let y := -ab.2.im / ab.1.im
    ⟨-ab.2.re - y * ab.1.re, y⟩
  have hsing : Set.Finite {z : ℂ | LinearMap.det (F z) = 0} := by
    apply (((End.finite_hasEigenvalue Jc).prod (End.finite_hasEigenvalue Uc)).image locate).subset
    intro z hz
    let Tc := (F z).baseChange ℂ
    have hsmul (r : ℝ) (T : End ℂ (ℂ ⊗[ℝ] E)) : (r : ℂ) • T = r • T :=
      algebraMap_smul ℂ r T
    have hTc : Tc = Uc + (z.re : ℂ) • 1 + (z.im : ℂ) • Jc := by
      simp only [Tc, F, Uc, Jc, LinearMap.baseChange_add, LinearMap.baseChange_smul,
        LinearMap.baseChange_one, hsmul]
    have hcomm : Commute Tc Jc := by
      rw [hTc]
      exact ((hUJ.map (End.baseChangeHom ℝ ℂ E)).add_left
        ((Commute.one_left Jc).smul_left _)).add_left ((Commute.refl Jc).smul_left _)
    have hdet : LinearMap.det Tc = 0 := by
      simp only [Tc, LinearMap.det_baseChange, show LinearMap.det (F z) = 0 from hz, map_zero]
    let K := LinearMap.ker Tc
    have hk : K ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
    let : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hk
    let Jk : End ℂ K := Jc.restrict (p := K) (fun v hv => LinearMap.mem_ker.mpr (by
      change (Tc * Jc) v = 0
      rw [hcomm.eq, End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]))
    obtain ⟨a, ha⟩ := Jk.exists_eigenvalue
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have hv0 : (v : ℂ ⊗[ℝ] E) ≠ 0 :=
      fun hv0 => (End.hasEigenvector_iff.mp hv).2 (Subtype.ext hv0)
    have hJv : Jc (v : ℂ ⊗[ℝ] E) = a • (v : ℂ ⊗[ℝ] E) :=
      congrArg Subtype.val hv.apply_eq_smul
    have haJ : Jc.HasEigenvalue a :=
      End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr hJv, hv0⟩)
    let b : ℂ := -(z.re : ℂ) - (z.im : ℂ) * a
    have hUv : Uc (v : ℂ ⊗[ℝ] E) = b • (v : ℂ ⊗[ℝ] E) := by
      have h := LinearMap.mem_ker.mp v.property
      rw [hTc] at h
      simp only [LinearMap.add_apply, LinearMap.smul_apply, End.one_apply, hJv,
        smul_smul] at h
      rw [add_assoc] at h
      change Uc _ = (-(z.re : ℂ) - (z.im : ℂ) * a) • _
      rw [sub_smul, neg_smul, eq_neg_of_add_eq_zero_left h, neg_add, sub_eq_add_neg]
    have hbU : Uc.HasEigenvalue b :=
      End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr hUv, hv0⟩)
    refine ⟨(a, b), ⟨haJ, hbU⟩, ?_⟩
    have hy : -b.im / a.im = z.im := by
      apply (div_eq_iff (complexification_eigenvalue_im_ne_zero J hJ a haJ)).2
      simp [b, Complex.mul_im]
    apply Complex.ext
    · change -b.re - (-b.im / a.im) * a.re = z.re
      rw [hy]
      simp [b, Complex.mul_re]
    · exact hy
  let B := Module.finBasis ℝ E
  have hcontinuous : Continuous (fun z => LinearMap.det (F z)) := by
    simp only [← LinearMap.det_toMatrix B, F, map_add, map_smul]
    fun_prop
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hpath : IsPathConnected {z : ℂ | LinearMap.det (F z) = 0}ᶜ :=
    hsing.countable.isPathConnected_compl_of_one_lt_rank hrank
  let d (t : ℝ) := LinearMap.det (t • U + (1 : End ℝ E))
  have hd : Continuous d := by
    simp only [d, ← LinearMap.det_toMatrix B, map_add, map_smul]
    fun_prop
  have hd0 : (0 : ℝ) ∈ {t | 0 < d t} := by simp [d]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hd).mem_nhds hd0)
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hdt : 0 < d t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  let w : ℂ := (t⁻¹ : ℝ)
  have hscale : t • F w = t • U + 1 := by
    simp [F, w, smul_add, smul_smul, mul_inv_cancel₀ ht.ne']
  have hw : 0 < LinearMap.det (F w) := by
    have h := LinearMap.det_smul t (F w)
    rw [hscale] at h
    have hd' : 0 < t ^ finrank ℝ E * LinearMap.det (F w) := h ▸ hdt
    exact pos_of_mul_pos_right hd' (by positivity)
  have hzero : (0 : ℂ) ∈ {z : ℂ | LinearMap.det (F z) = 0}ᶜ := by simpa [F] using hU
  have hw' : w ∈ {z : ℂ | LinearMap.det (F z) = 0}ᶜ := hw.ne'
  by_contra! h
  have hneg : LinearMap.det (F 0) < 0 := lt_of_le_of_ne (by simpa [F] using h) hzero
  obtain ⟨z, hz, hz0⟩ := hpath.isConnected.isPreconnected.intermediate_value
    hzero hw' hcontinuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (LinearMap.det (F 0)) (LinearMap.det (F w)) from
      ⟨hneg.le, hw.le⟩)
  exact hz hz0

end Langlands

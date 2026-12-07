import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative

/-!
# Induced actions in the fixed compact picture

Transporting the actions to the exponent-zero space makes the action
of the compact group constant and the action of the Lie algebra affine
in the inducing exponents.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Archimedean
open scoped BigOperators Manifold ContDiff Matrix Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

theorem changeExponents_inducedRep_apply (s t : Fin B.length → ℂ)
    (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π s) :
    changeExponents B π s t (inducedRep π s k f) =
      inducedRep π t k (changeExponents B π s t f) :=
  changeExponents_inducedRep_of_unitary B k f

theorem changeExponents_trans_apply (s t u : Fin B.length → ℂ) (f : inducedKFinite π s) :
    changeExponents B π t u (changeExponents B π s t f) = changeExponents B π s u f := by
  apply compactRestriction_injective (π := π) u
  simp

@[simp] theorem changeExponents_self_apply (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    changeExponents B π s s f = f := by
  apply compactRestriction_injective (π := π) s
  simp

theorem inducedRep_has_finite_orbit (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ∃ E : Submodule ℂ (inducedKFinite π s), FiniteDimensional ℂ E ∧ f ∈ E ∧
      ∀ k, ∀ w ∈ E, inducedRep π s k w ∈ E :=
  ⟨FiniteVectors.orbitSpan (inducedRep π s) f,
    kFiniteRep_isFiniteVector _ _ f, FiniteVectors.self_mem_orbitSpan _ _,
    fun k _ hw => (FiniteVectors.orbitSubrepresentation (inducedRep π s) f).apply_mem_toSubmodule k hw⟩

theorem inducedRep_weakly_continuous (s : Fin B.length → ℂ)
    (ℓ : inducedKFinite π s →ₗ[ℂ] ℂ) (f : inducedKFinite π s) :
    Continuous fun k => ℓ (inducedRep π s k f) :=
  kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1) _ f ℓ

private theorem exponentWeight_single_ofReal (i : Fin B.length) (g : GeneralLinear N F) :
    exponentWeight B (Pi.single i 1) g =
      ((exponentWeight B (Pi.single i 1) g).re : ℂ) ∧
      0 < (exponentWeight B (Pi.single i 1) g).re := by
  classical
  unfold exponentWeight
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, ← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_pos,
    and_self]

private def logWeight (i : Fin B.length) (g : GeneralLinear N F) : ℂ :=
  (Real.log (exponentWeight B (Pi.single i 1) g).re : ℝ)

private theorem exponentWeight_eq_exp (d : Fin B.length → ℂ) (g : GeneralLinear N F) :
    exponentWeight B d g = Complex.exp (∑ i, logWeight (B := B) i g * d i) := by
  classical
  conv_lhs => unfold exponentWeight
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold logWeight exponentWeight
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, ← Complex.ofReal_exp, Complex.ofReal_re,
    Real.log_exp]

private theorem contMDiff_logWeight (i : Fin B.length) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (logWeight (F := F) (B := B) i) := by
  classical
  have hr : ContMDiff (matrixModel F N) 𝓘(ℝ, ℝ) ∞
      (fun g : GeneralLinear N F => (exponentWeight B (Pi.single i 1) g).re) :=
    Complex.reCLM.contDiff.contMDiff.comp (contMDiff_exponentWeight B (Pi.single i 1))
  intro g
  have hlog : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.log
      ((exponentWeight B (Pi.single i 1) g).re) :=
    (Real.contDiffAt_log.mpr (exponentWeight_single_ofReal (B := B) i g).2.ne').contMDiffAt
  have hreal : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝ => (x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff
  exact hreal.contMDiffAt.comp g (hlog.comp g hr.contMDiffAt)

private theorem rightDerivative_exponentWeight (Y : Matrix (Fin N) (Fin N) F)
    (d : Fin B.length → ℂ) (g : GeneralLinear N F) :
    rightDerivative (matrixModel F N) Y (exponentWeight B d) g =
      exponentWeight B d g * ∑ i,
        rightDerivative (matrixModel F N) Y (logWeight (F := F) (B := B) i) g * d i := by
  have hw := LeviTensor.hasDerivAt_mul_expCurve (contMDiff_exponentWeight B d) g Y
  have hl (i : Fin B.length) :=
    (LeviTensor.hasDerivAt_mul_expCurve (contMDiff_logWeight (F := F) (B := B) i) g Y).mul_const (d i)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hl i)).cexp
  simp only [LeviTensor.expCurve_zero, mul_one] at h
  simp_rw [← exponentWeight_eq_exp] at h
  exact hw.unique h

/-- The Lie action transported from exponents `d` to the space at exponents zero. -/
def transportedLie (d : Fin B.length → ℂ)
    (Y : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F) : Module.End ℂ (inducedKFinite π 0) :=
  (changeExponents B π d 0).comp ((inducedLie π d Y).comp (changeExponents B π 0 d))

private theorem transportedLie_one_tmul_apply (Y : Matrix (Fin N) (Fin N) F)
    (d : Fin B.length → ℂ) (f : inducedKFinite π 0) (g : GeneralLinear N F) :
    (transportedLie d (1 ⊗ₜ[ℝ] Y) f).val g =
      (inducedLie π 0 (1 ⊗ₜ[ℝ] Y) f).val g +
        (∑ i, rightDerivative (matrixModel F N) Y (logWeight (F := F) (B := B) i) g * d i) * f.val g := by
  have hd : (changeExponents B π 0 d f).val = exponentWeight B d * f.val := by
    change exponentWeight B (d - 0) * f.val = _
    rw [sub_zero]
  change exponentWeight B (0 - d) g * (inducedLie π d (1 ⊗ₜ[ℝ] Y)
    (changeExponents B π 0 d f)).val g = _
  unfold inducedLie
  rw [kFiniteLie_one_tmul_apply_coe, kFiniteLie_one_tmul_apply_coe, hd,
    LeviTensor.rightDerivative_mul (contMDiff_exponentWeight B d) f.prop.1.1,
    rightDerivative_exponentWeight (B := B) Y d g]
  have hmul : exponentWeight B (0 - d) g * exponentWeight B d g = 1 := by
    rw [exponentWeight_eq_exp, exponentWeight_eq_exp, ← Complex.exp_add]
    simp only [zero_sub, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_add_cancel,
      Complex.exp_zero]
  simp only [mul_add, ← mul_assoc, hmul, one_mul]
  ring

/-- In the fixed compact picture the Lie action is affine in the exponents. -/
theorem transportedLie_affine (d : Fin B.length → ℂ) (Y : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite π 0) :
    transportedLie d Y f = inducedLie π 0 Y f +
      ∑ i, d i • (transportedLie (Pi.single i 1) Y f - inducedLie π 0 Y f) := by
  classical
  induction Y using TensorProduct.inductionOn with
  | tmul z Y =>
    suffices h : transportedLie d (1 ⊗ₜ[ℝ] Y) f = inducedLie π 0 (1 ⊗ₜ[ℝ] Y) f +
        ∑ i, d i • (transportedLie (Pi.single i 1) (1 ⊗ₜ[ℝ] Y) f -
          inducedLie π 0 (1 ⊗ₜ[ℝ] Y) f) by
      have hY : z ⊗ₜ[ℝ] Y = z • (1 ⊗ₜ[ℝ] Y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hY]
      simpa only [transportedLie, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, smul_add,
        smul_sub, Finset.smul_sum, smul_comm z (d _)] using congrArg (z • ·) h
    apply Subtype.ext
    funext g
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub,
      Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      transportedLie_one_tmul_apply]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp only [Pi.single_eq_same, mul_one]
    ring
  | add X Y hX hY =>
    simp only [transportedLie, map_add, LinearMap.add_apply, LinearMap.comp_apply] at hX hY ⊢
    rw [hX, hY]
    simp_rw [add_sub_add_comm, smul_add, Finset.sum_add_distrib]
    abel

end Langlands.NormalizedIntertwining.Archimedean

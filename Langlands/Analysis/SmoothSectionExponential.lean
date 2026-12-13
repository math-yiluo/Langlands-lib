import Langlands.Analysis.SmoothCartesianSection

/-! # Exponential multiplication on smooth sections -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff TensorProduct Topology

namespace Langlands.Analysis.SmoothCartesianGerm

open scoped Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} (hU : IsOpen U)

local notation "Eℂ" => ℂ ⊗[ℝ] E
local notation "S" => SymmetricAlgebra ℂ Eℂ
local notation "ι" => SymmetricAlgebra.ι ℂ Eℂ

private def exponentForm (μ : Eℂ →ₗ[ℂ] ℂ) : E →L[ℝ] ℂ :=
  ((μ.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ E 1)).toContinuousLinearMap

private theorem section_exp_smooth (μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU) :
    ContDiffOn ℝ ∞ (fun x => Complex.exp (μ (1 ⊗ₜ[ℝ] x)) * sectionEvaluation hU v x) U := by
  intro x hx
  exact ((exponentForm μ).contDiff.cexp.contDiffAt.mul
    (contDiffAt_sectionEvaluation hU v hx)).contDiffWithinAt

/-- Multiplication by the exponential of a form restricted to the real directions. -/
def sectionExponential (μ : Eℂ →ₗ[ℂ] ℂ) : smoothSections hU →ₗ[ℂ] smoothSections hU where
  toFun v := sectionOfFunction hU _ (section_exp_smooth hU μ v)
  map_add' v w := by
    apply eq_of_eqOn_sectionEvaluation hU
    intro x hx
    simp only [map_add, Pi.add_apply, sectionEvaluation_sectionOfFunction hU _ _ hx, mul_add]
  map_smul' c v := by
    apply eq_of_eqOn_sectionEvaluation hU
    intro x hx
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [sectionEvaluation_sectionOfFunction hU _ _ hx, sectionEvaluation_sectionOfFunction hU _ _ hx,
      mul_left_comm]

theorem sectionEvaluation_sectionExponential (μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU)
    {x : E} (hx : x ∈ U) :
    sectionEvaluation hU (sectionExponential hU μ v) x =
      Complex.exp (μ (1 ⊗ₜ[ℝ] x)) * sectionEvaluation hU v x :=
  sectionEvaluation_sectionOfFunction hU _ (section_exp_smooth hU μ v) hx

theorem sectionExponential_neg_cancel (μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU) :
    sectionExponential hU μ (sectionExponential hU (-μ) v) = v := by
  apply eq_of_eqOn_sectionEvaluation hU
  intro x hx
  rw [sectionEvaluation_sectionExponential hU _ _ hx, sectionEvaluation_sectionExponential hU _ _ hx,
    LinearMap.neg_apply, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Translation of a constant-coefficient symbol by the exponent. -/
def exponentialSymbolShift (μ : Eℂ →ₗ[ℂ] ℂ) : S →ₐ[ℂ] S :=
  SymmetricAlgebra.lift (ι + (Algebra.linearMap ℂ S).comp μ)

omit [FiniteDimensional ℝ E] in
theorem exponentialSymbolShift_ι (μ : Eℂ →ₗ[ℂ] ℂ) (z : Eℂ) :
    exponentialSymbolShift μ (ι z) = ι z + algebraMap ℂ S (μ z) := by
  rw [exponentialSymbolShift, SymmetricAlgebra.lift_ι_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem lift_exponentialSymbolShift (ν μ : Eℂ →ₗ[ℂ] ℂ) (p : S) :
    SymmetricAlgebra.lift ν (exponentialSymbolShift μ p) = SymmetricAlgebra.lift (ν + μ) p := by
  have he : (SymmetricAlgebra.lift ν).comp (exponentialSymbolShift μ) =
      SymmetricAlgebra.lift (ν + μ) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro z
    change SymmetricAlgebra.lift ν (exponentialSymbolShift μ (ι z)) =
      SymmetricAlgebra.lift (ν + μ) (ι z)
    rw [exponentialSymbolShift_ι, map_add, AlgHom.commutes, SymmetricAlgebra.lift_ι_apply,
      SymmetricAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun he p

private theorem realGenerator_sectionExponential (μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU)
    (y : E) : ι (1 ⊗ₜ[ℝ] y) • sectionExponential hU μ v =
      sectionExponential hU μ (ι (1 ⊗ₜ[ℝ] y) • v + μ (1 ⊗ₜ[ℝ] y) • v) := by
  apply eq_of_eqOn_sectionEvaluation hU
  intro x hx
  have hv := (contDiffAt_sectionEvaluation hU v hx).differentiableAt (by simp)
  have he : sectionEvaluation hU (sectionExponential hU μ v) =ᶠ[𝓝 x]
      (fun z => Complex.exp (exponentForm μ z)) * sectionEvaluation hU v :=
    (hU.eventually_mem hx).mono fun _ hz => sectionEvaluation_sectionExponential hU μ v hz
  rw [← fderiv_sectionEvaluation hU _ hx, he.fderiv_eq,
    ((exponentForm μ).hasFDerivAt.cexp.mul hv.hasFDerivAt).fderiv,
    sectionEvaluation_sectionExponential hU _ _ hx, map_add, Pi.add_apply, map_smul (sectionEvaluation hU) (μ (1 ⊗ₜ[ℝ] y)),
    Pi.smul_apply, ← fderiv_sectionEvaluation hU _ hx]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change Complex.exp (μ (1 ⊗ₜ[ℝ] x)) * fderiv ℝ (sectionEvaluation hU v) x y +
      sectionEvaluation hU v x * (Complex.exp (μ (1 ⊗ₜ[ℝ] x)) * μ (1 ⊗ₜ[ℝ] y)) = _
  ring

private theorem generator_sectionExponential (μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU)
    (z : Eℂ) : ι z • sectionExponential hU μ v =
      sectionExponential hU μ (ι z • v + μ z • v) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht =>
    rw [map_add, add_smul, hz, ht, ← map_add, map_add μ, add_smul, add_smul,
      add_add_add_comm (ι z • v)]
  | tmul c y =>
    rw [show c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, smul_assoc, smul_assoc c _ v, smul_assoc c _ v, ← smul_add, map_smul,
      realGenerator_sectionExponential]

/-- Conjugation of a constant-coefficient operator by exponential multiplication. -/
theorem smul_sectionExponential (μ : Eℂ →ₗ[ℂ] ℂ) (p : S) (v : smoothSections hU) :
    p • sectionExponential hU μ v = sectionExponential hU μ (exponentialSymbolShift μ p • v) := by
  induction p using SymmetricAlgebra.induction generalizing v with
  | algebraMap c => rw [AlgHom.commutes, algebraMap_smul S, algebraMap_smul S, map_smul]
  | «ι» z => rw [exponentialSymbolShift_ι, add_smul, algebraMap_smul S, generator_sectionExponential]
  | add p q hp hq => simp only [map_add, add_smul, hp, hq]
  | mul p q hp hq => rw [mul_smul, hq, hp, map_mul, mul_smul]

/-- A common power bound for the kernel of evaluation is preserved when
the evaluation point and the section are shifted together. -/
theorem pow_smul_sectionExponential_eq_zero (ν μ : Eℂ →ₗ[ℂ] ℂ) (v : smoothSections hU)
    (n : ℕ) (hv : ∀ p : S, SymmetricAlgebra.lift ν p = 0 → p ^ n • v = 0)
    (p : S) (hp : SymmetricAlgebra.lift (ν + μ) p = 0) :
    p ^ n • sectionExponential hU μ v = 0 := by
  rw [smul_sectionExponential, map_pow, hv _ ((lift_exponentialSymbolShift ν μ p).trans hp), map_zero]

end Langlands.Analysis.SmoothCartesianGerm

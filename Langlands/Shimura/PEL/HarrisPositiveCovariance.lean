import Langlands.Shimura.PEL.HarrisPositiveExponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Evaluation covariance along the Harris positive directions -/

noncomputable section

open Algebra NumberField
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "X" => harrisRealSplitGenerator D C
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "𝔤" => D.complexLieAlgebra
local notation "realPos" =>
  (fun Y : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y) '' {Y | HarrisRealPositiveDirection D C Y}

omit [IsScalarTower E F A] in
private theorem exists_tensor_split (z : 𝔤) :
    ∃ U V : D.realLieAlgebra, z = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V := by
  induction z using TensorProduct.inductionOn with
  | tmul c U =>
    refine ⟨c.re • U, c.im • U, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simpa only [Algebra.smul_def, Complex.coe_algebraMap, mul_one] using c.re_add_im.symm
  | add z w hz hw =>
    obtain ⟨U, V, rfl⟩ := hz
    obtain ⟨U', V', rfl⟩ := hw
    refine ⟨U + U', V + V', ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

private def tensorComponent (part : ℂ →ₗ[ℝ] ℝ) : 𝔤 →ₗ[ℝ] D.realLieAlgebra :=
  (TensorProduct.lid ℝ D.realLieAlgebra).toLinearMap.comp (TensorProduct.map part LinearMap.id)

omit [IsScalarTower E F A] in
private theorem tensorComponent_tmul (part : ℂ →ₗ[ℝ] ℝ) (c : ℂ) (U : D.realLieAlgebra) :
    tensorComponent D part (c ⊗ₜ[ℝ] U) = part c • U := by
  simp [tensorComponent]

private theorem complexEigenvector_mem_realPositiveSpan {k : ℝ} (hk : 0 < k) {z : 𝔤}
    (hz : ⁅(1 : ℂ) ⊗ₜ[ℝ] X, z⁆ = (k : ℂ) • z) : z ∈ Submodule.span ℂ realPos := by
  obtain ⟨U, V, rfl⟩ := exists_tensor_split D z
  have moveScalar (c : ℂ) (Y : D.realLieAlgebra) :
      (k : ℂ) • (c ⊗ₜ[ℝ] Y) = c ⊗ₜ[ℝ] (k • Y) := by
    rw [show (k : ℂ) = algebraMap ℝ ℂ k from rfl, algebraMap_smul ℂ, TensorProduct.tmul_smul]
  have h := hz
  rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] X : 𝔤) (1 ⊗ₜ[ℝ] U) (Complex.I ⊗ₜ[ℝ] V),
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    one_mul, one_mul, smul_add, moveScalar, moveScalar] at h
  have hU : ⁅X, U⁆ = k • U := by
    simpa only [map_add, tensorComponent_tmul, Complex.reLm_coe, Complex.one_re,
      Complex.I_re, one_smul, zero_smul, add_zero] using congrArg (tensorComponent D Complex.reLm) h
  have hV : ⁅X, V⁆ = k • V := by
    simpa only [map_add, tensorComponent_tmul, Complex.imLm_coe, Complex.one_im,
      Complex.I_im, one_smul, zero_smul, zero_add] using congrArg (tensorComponent D Complex.imLm) h
  have hmU : (1 : ℂ) ⊗ₜ[ℝ] U ∈ Submodule.span ℂ realPos :=
    Submodule.subset_span ⟨U, ⟨k, hk, hU⟩, rfl⟩
  have hmV : (1 : ℂ) ⊗ₜ[ℝ] V ∈ Submodule.span ℂ realPos :=
    Submodule.subset_span ⟨V, ⟨k, hk, hV⟩, rfl⟩
  have hIV : Complex.I ⊗ₜ[ℝ] V ∈ Submodule.span ℂ realPos := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (Submodule.span ℂ realPos).smul_mem Complex.I hmV
  exact (Submodule.span ℂ realPos).add_mem hmU hIV

/-- The actual complex Witt-positive Lie algebra is spanned by complexifications
of positive real split eigendirections. -/
theorem harrisActualWittPositive_mem_realPositiveSpan (Z : positive a b) :
    D.harrisActualWittLie C Z ∈ Submodule.span ℂ realPos := by
  change D.harrisActualWittLie C (Z : Mat) ∈ Submodule.span ℂ realPos
  rw [Matrix.matrix_eq_sum_single (Z : Mat), map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases hij : weight a b j < weight a b i
  · let k : ℤ := weight a b i - weight a b j
    have hk : 0 < (k : ℝ) := by exact_mod_cast sub_pos.mpr hij
    apply complexEigenvector_mem_realPositiveSpan D C hk
    have h := congrArg (D.harrisActualWittLie C)
      (lie_splitElement_single a b i j (Z.1 i j))
    rw [LieHom.map_lie, map_smul, ← harrisRealSplitGenerator_complex D C] at h
    simpa only [Complex.ofReal_intCast] using h
  · rw [mem_positive.mp Z.property i j (le_of_not_gt hij), Matrix.single_zero, map_zero]
    exact Submodule.zero_mem _

variable {V M W : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Compatible derivatives of the positive split orbits and their evaluation
covariance give annihilation of the full complex Witt-positive Lie algebra. -/
def HarrisPositiveCovarianceStatement (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (s : ℂ) : Prop :=
  (∀ (Y : D.realLieAlgebra), HarrisRealPositiveDirection D C Y → ∀ v,
    HasDerivAt (fun t : ℝ => act (D.pointsExp C (t • Y)) (j v))
      (j (π ((1 : ℂ) ⊗ₜ[ℝ] Y) v)) 0) →
  (∀ (Y : D.realLieAlgebra) (hY : HarrisRealPositiveDirection D C Y) (v : V) (t : ℝ),
    ev (act (D.pointsExp C (t • Y)) (j v)) =
      (harrisRealRankOneTwist D C (Nat.succ_pos r) s (harrisRealPositivePoint D C hY t) : ℂ) •
        ev (j v)) →
  ∀ Z : positive a b, (ev.toLinearMap.comp j).comp (π (D.harrisActualWittLie C Z)) = 0

theorem harrisPositiveCovariance (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (s : ℂ) :
    HarrisPositiveCovarianceStatement D C π act j ev s := by
  intro hderiv hcov Z
  apply LinearMap.ext
  intro v
  let eval : 𝔤 →ₗ[ℂ] W :=
    { toFun := fun z => ev (j (π z v))
      map_add' := by intro z w; simp
      map_smul' := by intro c z; simp }
  have hker : Submodule.span ℂ realPos ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro z ⟨Y, hY, rfl⟩
    apply LinearMap.mem_ker.mpr
    have heval := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hderiv Y hY v)
    change HasDerivAt (fun t : ℝ => ev (act (D.pointsExp C (t • Y)) (j v)))
      (ev (j (π ((1 : ℂ) ⊗ₜ[ℝ] Y) v))) 0 at heval
    have hconstant : (fun t : ℝ => ev (act (D.pointsExp C (t • Y)) (j v))) =
        fun _ : ℝ => ev (j v) := by
      funext t
      rw [hcov Y hY v t, (harrisPositiveExponential D C Y hY t).2 s, Units.val_one, one_smul]
    rw [hconstant] at heval
    exact heval.unique (hasDerivAt_const (0 : ℝ) (ev (j v)))
  exact LinearMap.mem_ker.mp (hker (harrisActualWittPositive_mem_realPositiveSpan D C Z))

end Langlands.Shimura.KottwitzReal

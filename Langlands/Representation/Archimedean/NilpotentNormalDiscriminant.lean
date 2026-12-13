import Langlands.Algebra.NilpotentNormalEuler
import Langlands.Algebra.RealAdjointDiscriminant
import Langlands.Algebra.RealAdjointDisplacementInverse
import Langlands.Analysis.LinearContractionIntegrability
import Langlands.Representation.Archimedean.RealAdjointSliceRegularity

/-! # Integrability at the centre of a nilpotent slice -/

noncomputable section

open MeasureTheory Module LieAlgebra Langlands.Algebra
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open private exp_apply_eigenvector from Langlands.Algebra.RealAdjointDisplacementInverse

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {x : L} (d : NilpotentNormalEulerData x)

local notation "V" => (Fin (finrank ℝ d.normal) → ℝ)

/-- The time minus one map for the normal Euler field in its eigenbasis. -/
def normalEulerContraction : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => Real.exp (-d.weight i) * v i
      invFun := fun v i => Real.exp (d.weight i) * v i
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm]
      left_inv := by intro v; ext i; simp [← mul_assoc, ← Real.exp_add]
      right_inv := by intro v; ext i; simp [← mul_assoc, ← Real.exp_add] }

omit [FiniteDimensional ℝ L] in
theorem normalEulerContraction_norm_lt_one :
    ‖(normalEulerContraction d).toContinuousLinearMap‖ < 1 := by
  refine lt_of_le_of_lt (b := Real.exp (-1)) ?_ (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖Real.exp (-d.weight i) * v i‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul _ (norm_le_pi_norm v i) (norm_nonneg _) (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))

omit [FiniteDimensional ℝ L] in
theorem normalEulerContraction_det :
    (normalEulerContraction d).toContinuousLinearMap.det =
      Real.exp (-(LinearMap.trace ℝ d.normal d.dilation)) := by
  have ht : LinearMap.trace ℝ d.normal d.dilation = ∑ i, d.weight i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ d.basis, Matrix.trace]
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, d.dilation_basis_eq]
  let A := (normalEulerContraction d).toContinuousLinearMap.toLinearMap
  have hm : LinearMap.toMatrix' A = Matrix.diagonal (fun i => Real.exp (-d.weight i)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change Real.exp (-d.weight i) * (Pi.single j 1 : V) i = _
    simp [Pi.single_apply, mul_ite]
  change LinearMap.det A = _
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal, ← Real.exp_sum, Finset.sum_neg_distrib, ht]

/-- The affine normal slice in weight coordinates. -/
def normalEulerSlice (v : V) : L := x + (d.basis.equivFun.symm v : L)

theorem continuous_normalEulerSlice : Continuous (normalEulerSlice d) :=
  continuous_const.add (d.normal.subtype.comp d.basis.equivFun.symm.toLinearMap).continuous_of_finiteDimensional

private theorem normalEulerSlice_contraction (v : V) :
    normalEulerSlice d (normalEulerContraction d v) = Real.exp (-1) •
      realAdjointParameterLieEquiv (fun _ : Fin 1 => d.cartan) (fun _ => 1 / 2) (normalEulerSlice d v) := by
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  let e := realAdjointParameterLieEquiv (fun _ : Fin 1 => d.cartan) (fun _ => 1 / 2)
  have he (y : L) (c : ℝ) (h : ⁅d.cartan, y⁆ = c • y) :
      e y = Real.exp (c / 2) • y := by
    change realAdjointParameterLieEquiv _ _ y = _
    rw [realAdjointParameterLieEquiv_apply, adjointParameterProduct, adjointParameterProduct, mul_one]
    apply exp_apply_eigenvector
    rw [smul_apply, continuousRealLieAdjoint_apply, h, smul_smul]
    congr 1
    ring
  have hb (i : Fin (finrank ℝ d.normal)) :
      e (d.basis i : L) = Real.exp (-(d.indexWeight i : ℝ) / 2) • (d.basis i : L) :=
    he _ _ (congrArg (fun z : d.normal => (z : L)) (d.cartan_basis_eq i))
  change normalEulerSlice d _ = Real.exp (-1) • e (normalEulerSlice d v)
  simp only [normalEulerSlice, Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    map_add, he x 2 d.lie_cartan_eq, map_sum, map_smul, hb, smul_add, Finset.smul_sum, smul_smul]
  rw [← Real.exp_add, show (-1 : ℝ) + 2 / 2 = 0 by norm_num, Real.exp_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Real.exp (-d.weight i) * v i) • (d.basis i : L) = _
  rw [mul_left_comm, ← Real.exp_add, mul_comm (v i)]
  unfold NilpotentNormalEulerData.weight
  ring_nf

theorem inverseSqrtRealAdjointDiscriminant_normalEulerContraction (v : V) :
    inverseSqrtRealAdjointDiscriminant (normalEulerSlice d (normalEulerContraction d v)) =
      Real.exp (((finrank ℝ L - LieAlgebra.rank ℝ L : ℕ) : ℝ) / 2) *
        inverseSqrtRealAdjointDiscriminant (normalEulerSlice d v) := by
  rw [normalEulerSlice_contraction, inverseSqrtRealAdjointDiscriminant_exp_smul,
    inverseSqrtRealAdjointDiscriminant_lieEquiv, mul_neg_one, neg_neg]

/-- Integrability on the punctured slice suffices at the nilpotent point. -/
theorem integrableOn_normalEulerSlice [Nontrivial L] (hx : IsNilpotent (ad ℝ L x))
    (μ : Measure V) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (hOff : LocallyIntegrableOn (inverseSqrtRealAdjointDiscriminant ∘ normalEulerSlice d)
      (Metric.closedBall (0 : V) r \ {0}) μ) :
    IntegrableOn (inverseSqrtRealAdjointDiscriminant ∘ normalEulerSlice d)
      (Metric.closedBall (0 : V) r) μ := by
  let m := ((finrank ℝ L - LieAlgebra.rank ℝ L : ℕ) : ℝ) / 2
  refine Langlands.Analysis.integrableOn_closedBall_of_linear_contraction μ
    (normalEulerContraction d) (normalEulerContraction_norm_lt_one d) hr ?_
    (b := ENNReal.ofReal (Real.exp m)) ?_ ?_ hOff
  · exact (Real.continuous_sqrt.comp (continuous_realAdjointDiscriminant.comp
      (continuous_normalEulerSlice d))).measurable.inv
  · intro v _
    simp only [Function.comp_apply, inverseSqrtRealAdjointDiscriminant_normalEulerContraction,
      enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le, m, le_refl]
  · have hm : m ≤ (finrank ℝ L : ℝ) / 2 := by
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)
    rw [normalEulerContraction_det, abs_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.ofReal_lt_one,
      Real.exp_lt_one_iff]
    linarith [d.half_finrank_lt_trace_dilation hx]

end Langlands.Archimedean

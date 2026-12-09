import Langlands.Algebra.MatrixPositiveLog
import Langlands.Algebra.PositiveInvolutionMatrix
import Langlands.Representation.Archimedean.CoverOppositeCell
import Langlands.Representation.Archimedean.CoverSchwartzSpace

/-!
# Growth of the lifted split coordinate

The linear projection onto the Levi factor controls the split exponential
and its inverse by the algebraic scale. Self-adjoint functional calculus
then bounds the logarithmic split coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Filter Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura NormedSpace Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The common height bound for the ambient exponential and its inverse. -/
def splitExponentialHeight (X : 𝔸) : ℝ :=
  max 1 (max ‖exp X‖ ‖exp (-X)‖)

private theorem norm_matrix_le_log_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsSelfAdjoint T) {b : ℝ} (hb : 1 ≤ b)
    (hPlus : ‖exp T‖ ≤ b) (hMinus : ‖exp (-T)‖ ≤ b) : ‖T‖ ≤ Real.log b := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hscalar {S : Matrix ι ι ℝ} (hS : IsSelfAdjoint S) {t : ℝ} (ht : t ∈ spectrum ℝ S) :
      Real.exp t ≤ ‖exp S‖ := by
    have h := norm_apply_le_norm_cfc Real.exp S ht Real.continuous_exp.continuousOn hS
    rwa [CFC.real_exp_eq_normedSpace_exp hS, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le] at h
  rw [← cfc_id ℝ T hT]
  refine norm_cfc_le (Real.log_nonneg hb) fun t ht => ?_
  rw [id_eq, Real.norm_eq_abs, abs_le]
  have hneg : -t ∈ spectrum ℝ (-T) := by
    rw [← spectrum.neg_eq]
    exact Set.neg_mem_neg.mpr ht
  exact ⟨neg_le.mp ((Real.le_log_iff_exp_le hb₀).mpr ((hscalar hT.neg hneg).trans hMinus)),
    (Real.le_log_iff_exp_le hb₀).mpr ((hscalar hT ht).trans hPlus)⟩

namespace RealReductiveGroup

set_option maxHeartbeats 600000 in
/-- In the ambient algebra, a dagger-fixed logarithm has norm bounded by the logarithm
of a common bound for the exponential and its inverse. -/
theorem exists_exp_div_norm_le_of_dagger_eq :
    ∃ B > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ X : 𝔸, R.dagger X = X →
      Real.exp (‖X‖ / B) ≤ C * splitExponentialHeight X := by
  classical
  let ρ := AlgebraInvolution.regularMatrix R.dagger_isPositive
  let T := ρ.toLinearMap.toContinuousLinearMap
  let L := (LinearMap.leftInverse ρ.toLinearMap).toContinuousLinearMap
  let B := max 1 ‖L‖
  let C := max 1 ‖T‖
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨B, hB, C, hC, fun X hX => ?_⟩
  let b := C * splitExponentialHeight X
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hC (le_max_left _ _)
  have hSX : IsSelfAdjoint (ρ X) := by
    change star (ρ X) = ρ X
    rw [← AlgebraInvolution.regularMatrix_apply_involution, hX]
  have hExp (Y : 𝔸) : ρ (NormedSpace.exp Y) = NormedSpace.exp (ρ Y) := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    exact map_exp ρ ρ.toLinearMap.continuous_of_finiteDimensional Y
  have hρ (Y : 𝔸) : ‖ρ Y‖ ≤ C * ‖Y‖ :=
    (T.le_opNorm Y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg Y))
  have hplus : ‖NormedSpace.exp (ρ X)‖ ≤ b := by
    rw [← hExp]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans hC))
  have hminus : ‖NormedSpace.exp (-(ρ X))‖ ≤ b := by
    rw [← map_neg, ← hExp]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hC))
  have hL : L (ρ X) = X :=
    LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (AlgebraInvolution.regularMatrix_injective R.dagger_isPositive)) X
  have hbound : ‖X‖ ≤ B * ‖ρ X‖ := by
    calc
      ‖X‖ = ‖L (ρ X)‖ := congrArg norm hL.symm
      _ ≤ ‖L‖ * ‖ρ X‖ := L.le_opNorm _
      _ ≤ B * ‖ρ X‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le hb)).mp
  apply (div_le_iff₀ hB).mpr
  rw [mul_comm (Real.log b)]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (norm_matrix_le_log_height hSX hb hplus hminus) hB.le)

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

include hp hP in
/-- The exponential of the norm of the lifted split logarithm, after a fixed rescaling,
is bounded by a fixed multiple of the algebraic scale. -/
theorem exists_exp_norm_coverSplitCoordinate_le :
    ∃ B > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ g : E,
      Real.exp (‖P.coverSplitCoordinate p hp hP g‖ / B) ≤ C * coverAlgebraicScale R p g := by
  obtain ⟨B, hB, C, hC, hbound⟩ := R.exists_exp_div_norm_le_of_dagger_eq
  let π := P.leviProjection.toContinuousLinearMap
  let D := max 1 ‖π‖
  have hD : 1 ≤ D := le_max_left _ _
  let u := R.toUnits.comp p
  have hcont : Continuous (fun k : G => (R.toUnits k : 𝔸)) :=
    Units.continuous_val.comp R.isEmbedding.continuous
  obtain ⟨M, hM⟩ := R.isCompact_maximalCompact.exists_bound_of_continuousOn hcont.continuousOn
  let M' := max 1 M
  have hM' : 1 ≤ M' := le_max_left _ _
  refine ⟨B, hB, C * (D * M'), one_le_mul_of_one_le_of_one_le hC
    (one_le_mul_of_one_le_of_one_le hD hM'), ?_⟩
  intro g
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP g
  let g' := (k : E) * P.coverA p X * (n : E)
  let z := u (P.coverA p X)
  let v := u (n : E)
  let H := coverAlgebraicScale R p g'
  have hH : 1 ≤ H := le_max_left _ _
  have hz : z ∈ P.leviUnits :=
    P.toUnits_mem_leviUnits_iff.mpr (P.project_coverA_mem_leviSubgroup p hp X)
  have hv : v ∈ P.contractUnits :=
    P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup
      (P.project_coverN_mem_nilradicalSubgroup p hp n.property)
  have hfac : z * v = (u (k : E))⁻¹ * u g' := by
    simp only [g', z, v, map_mul, mul_assoc, inv_mul_cancel_left]
  have hk : ‖(u (k : E) : 𝔸)‖ ≤ M' := (hM _ k.property).trans (le_max_right _ _)
  have hki : ‖((u (k : E))⁻¹ : 𝔸ˣ).val‖ ≤ M' := by
    rw [← map_inv]
    exact (hM _ (k⁻¹ : R.coverMaximalCompact p).property).trans (le_max_right _ _)
  have hg : ‖(u g' : 𝔸)‖ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hgi : ‖((u g')⁻¹ : 𝔸ˣ).val‖ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hπ (y : 𝔸) : ‖π y‖ ≤ D * ‖y‖ :=
    (π.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hzNorm : ‖(z : 𝔸)‖ ≤ D * M' * H := by
    calc
      _ = ‖π ((z * v : 𝔸ˣ) : 𝔸)‖ := by
        change ‖(z : 𝔸)‖ = ‖P.leviProjection ((z * v : 𝔸ˣ) : 𝔸)‖
        rw [P.leviProjection_mul hz hv]
      _ ≤ D * ‖((z * v : 𝔸ˣ) : 𝔸)‖ := hπ _
      _ ≤ D * (M' * H) := by
        rw [hfac, Units.val_mul]
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul hki hg (norm_nonneg _) (zero_le_one.trans hM'))) (zero_le_one.trans hD)
      _ = _ := (mul_assoc _ _ _).symm
  have hziNorm : ‖(z⁻¹ : 𝔸ˣ).val‖ ≤ D * M' * H := by
    calc
      _ = ‖π (((z * v)⁻¹ : 𝔸ˣ) : 𝔸)‖ := by
        change ‖(z⁻¹ : 𝔸ˣ).val‖ = ‖P.leviProjection (((z * v)⁻¹ : 𝔸ˣ) : 𝔸)‖
        rw [P.leviProjection_mul_inv hz hv]
      _ ≤ D * ‖(((z * v)⁻¹ : 𝔸ˣ) : 𝔸)‖ := hπ _
      _ ≤ D * (M' * H) := by
        rw [hfac, mul_inv_rev, inv_inv, Units.val_mul, mul_comm M']
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul hgi hk (norm_nonneg _) (zero_le_one.trans hH))) (zero_le_one.trans hD)
      _ = _ := (mul_assoc _ _ _).symm
  have hzexp : (z : 𝔸) = exp (X : 𝔸) := by
    change (R.toUnits (p (R.coverExp p ⟨X, P.splitPart_le X.property⟩)) : 𝔸) = _
    rw [R.project_coverExp p hp, R.coe_toUnits_exp]
  have hziexp : (z⁻¹ : 𝔸ˣ).val = exp (-(X : 𝔸)) := by
    have hneg : P.coverA p (-X) = (P.coverA p X)⁻¹ := by
      calc
        _ = P.coverA p (-X) * P.coverA p X * (P.coverA p X)⁻¹ :=
          (mul_inv_cancel_right _ _).symm
        _ = _ := by
          rw [← P.coverA_add p hp, neg_add_cancel, P.coverA_zero p hp, one_mul]
    change ((u (P.coverA p X))⁻¹ : 𝔸ˣ).val = _
    rw [← map_inv, ← hneg]
    change (R.toUnits (p (R.coverExp p ⟨-X, P.splitPart_le (-X).property⟩)) : 𝔸) = _
    rw [R.project_coverExp p hp, R.coe_toUnits_exp]
  rw [P.coverSplitCoordinate_coverKAN p hp hP]
  change Real.exp (‖(X : 𝔸)‖ / B) ≤ (C * (D * M')) * H
  rw [mul_assoc]
  apply (hbound (X : 𝔸) (P.dagger_eq _ X.property)).trans
  rw [splitExponentialHeight, ← hzexp, ← hziexp]
  exact mul_le_mul_of_nonneg_left
    (max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hM') hH)
      (max_le hzNorm hziNorm)) (zero_le_one.trans hC)

end ParabolicPair

end Langlands.RealReductive

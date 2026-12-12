import Langlands.Algebra.PositiveInvolutionMatrix
import Langlands.Algebra.RealMatrixFunctionalCalculusRange
import Langlands.Geometry.Metric.PositiveMatrixSubgroupCone

/-! # The trace metric on positive units of a real algebra with positive involution -/

noncomputable section

open Matrix Langlands.Geometry.Metric
open scoped Matrix.Norms.Frobenius

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  {σ : AlgebraInvolution ℝ A} (hσ : σ.IsPositive)

local notation "ι" => Fin (Module.finrank ℝ A)
local notation "Mat" => Matrix ι ι ℝ
local notation "ρ" => regularMatrix hσ

/-- The regular representation on the units of the algebra. -/
def regularMatrixUnits : Aˣ →* GL ι ℝ := Units.map (ρ).toMonoidHom

/-- The positive units in their faithful regular matrix realization. -/
abbrev PositiveCone := PositiveMatrix.SubgroupCone (regularMatrixUnits hσ).range

/-- The cone represents exactly the units whose regular matrices are positive definite. -/
def positiveConeEquiv : {a : Aˣ // (ρ (a : A)).PosDef} ≃ PositiveCone hσ := by
  refine Equiv.ofBijective
    (fun a => ⟨⟨regularMatrixUnits hσ a.val, a.property⟩, ⟨a.val, rfl⟩⟩) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Units.ext
    apply regularMatrix_injective hσ
    exact congrArg (fun P : PositiveCone hσ => P.val.matrix) hab
  · rintro ⟨⟨M, hM⟩, h⟩
    obtain ⟨u, hu⟩ := h
    change regularMatrixUnits hσ u = M at hu
    subst M
    exact ⟨⟨u, hM⟩, rfl⟩

private theorem mem_regularMatrixUnits_range_iff (M : GL ι ℝ) :
    M ∈ (regularMatrixUnits hσ).range ↔
      M.val ∈ (ρ).toLinearMap.range ∧ (M⁻¹).val ∈ (ρ).toLinearMap.range := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u.val, rfl⟩, ?_⟩
    rw [← map_inv]
    exact ⟨(u⁻¹).val, rfl⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change ρ a = M.val at ha
    change ρ b = (M⁻¹).val at hb
    have hab : a * b = 1 := regularMatrix_injective hσ (by
      rw [_root_.map_mul (ρ), ha, hb, _root_.map_one (ρ), Units.mul_inv])
    have hba : b * a = 1 := regularMatrix_injective hσ (by
      rw [_root_.map_mul (ρ), ha, hb, _root_.map_one (ρ), Units.inv_mul])
    exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

private theorem isClosed_regularMatrixUnits_range :
    IsClosed ((regularMatrixUnits hσ).range : Set (GL ι ℝ)) := by
  have hW : IsClosed ((ρ).toLinearMap.range : Set Mat) :=
    (ρ).toLinearMap.range.closed_of_finiteDimensional
  convert (hW.preimage Units.continuous_val).inter
      (hW.preimage (Units.continuous_val.comp continuous_inv)) using 1
  ext M
  exact mem_regularMatrixUnits_range_iff hσ M

private theorem star_mem_regularMatrixUnits_range ⦃g⦄
    (hg : g ∈ (regularMatrixUnits hσ).range) : star g ∈ (regularMatrixUnits hσ).range := by
  obtain ⟨u, rfl⟩ := hg
  exact ⟨σ.units u, Units.ext (regularMatrix_apply_involution hσ u.val)⟩

open scoped Matrix.Norms.L2Operator in
private theorem matrix_power_eq_cfc {n : Type} [Fintype n] [DecidableEq n]
    (P : PositiveMatrix n) (t : ℝ) :
    (PositiveMatrix.power P t).matrix = cfc (fun x : ℝ => x ^ t) P.matrix := by
  change _ = cfc (fun x : ℝ => x ^ t) P.unit.val
  rw [P.posDef.isHermitian.cfc_eq]
  simp [PositiveMatrix.matrix, PositiveMatrix.power, Group.AlgebraicPolar.positivePower,
    Group.AlgebraicMatrixPowers.conjugatedPower, Group.AlgebraicMatrixPowers.diagonalPower,
    Group.PositivePowerPolynomial.powerPoint, Matrix.IsHermitian.cfc, MulAut.conj_apply,
    Unitary.conjStarAlgAut_apply, Function.comp_def]
  rfl

open scoped Matrix.Norms.L2Operator in
private theorem power_mem_regularMatrixUnits_range (P : PositiveCone hσ) (t : ℝ) :
    (PositiveMatrix.power P.val t).unit ∈ (regularMatrixUnits hσ).range := by
  obtain ⟨a, ha⟩ := ((mem_regularMatrixUnits_range_iff hσ P.val.unit).mp P.property).1
  change ρ a = P.val.matrix at ha
  have hex (s : ℝ) : ∃ b, ρ b = (PositiveMatrix.power P.val s).matrix := by
    rw [matrix_power_eq_cfc, ← ha]
    exact Langlands.Algebra.exists_map_eq_cfc ρ a
      (ha.symm ▸ P.val.posDef.isHermitian.isSelfAdjoint) (fun x : ℝ => x ^ s)
  refine (mem_regularMatrixUnits_range_iff hσ _).mpr ⟨hex t, ?_⟩
  rw [← PositiveMatrix.unit_power_neg]
  exact hex (-t)

instance positiveConeCompleteSpace : CompleteSpace (PositiveCone hσ) :=
  PositiveMatrix.SubgroupCone.completeSpace (isClosed_regularMatrixUnits_range hσ)

/-- The positive units satisfy the semi-parallelogram law for the trace metric. -/
theorem positiveCone_isNonpositivelyCurved : KP.IsNonpositivelyCurved (PositiveCone hσ) :=
  PositiveMatrix.SubgroupCone.isNonpositivelyCurved
    (star_mem_regularMatrixUnits_range hσ) (power_mem_regularMatrixUnits_range hσ)

instance positiveConeMulAction : MulAction Aˣ (PositiveCone hσ) :=
  letI := PositiveMatrix.SubgroupCone.mulAction (star_mem_regularMatrixUnits_range hσ)
  MulAction.compHom _ (regularMatrixUnits hσ).rangeRestrict

/-- The units of the algebra act isometrically by congruence. -/
theorem positiveCone_isometry_smul (a : Aˣ) : Isometry (fun P : PositiveCone hσ => a • P) :=
  PositiveMatrix.SubgroupCone.isometry_congr (star_mem_regularMatrixUnits_range hσ)
    ((regularMatrixUnits hσ).rangeRestrict a)

/-- The Frobenius norm in the regular realization is the involution trace norm. -/
theorem norm_regularMatrix_sq (x : A) :
    ‖ρ x‖ ^ 2 = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (σ x * x)) := by
  rw [PositiveMatrix.norm_sq_eq_trace, Matrix.trace_mul_comm, ← regularMatrix_apply_involution,
    ← _root_.map_mul (ρ)]
  exact (LinearMap.trace_eq_matrix_trace ℝ _ _).symm

/-- The logarithm of the normalized point comes from the algebra and its squared trace norm
is the squared distance. -/
theorem positiveCone_dist_sq_eq_trace (P Q : PositiveCone hσ) :
    ∃ x : A, σ x = x ∧ ρ x = (PositiveMatrix.relative P.val Q.val).log ∧
      dist P Q ^ 2 = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ (σ x * x)) := by
  let g : (regularMatrixUnits hσ).range :=
    ⟨PositiveMatrix.root P.val, power_mem_regularMatrixUnits_range hσ P (1 / 2)⟩
  let C := PositiveMatrix.SubgroupCone.congr (star_mem_regularMatrixUnits_range hσ) g⁻¹ Q
  obtain ⟨a, ha⟩ := ((mem_regularMatrixUnits_range_iff hσ C.val.unit).mp C.property).1
  change ρ a = C.val.matrix at ha
  obtain ⟨x, hx⟩ := Langlands.Algebra.exists_map_eq_cfc ρ a
    (ha.symm ▸ C.val.posDef.isHermitian.isSelfAdjoint) Real.log
  have hx' : ρ x = (PositiveMatrix.relative P.val Q.val).log := by
    rw [hx, ha]
    rfl
  have hself : σ x = x := by
    apply regularMatrix_injective hσ
    rw [regularMatrix_apply_involution, hx']
    exact (PositiveMatrix.log_isSelfAdjoint _).star_eq
  refine ⟨x, hself, hx', ?_⟩
  change ‖(PositiveMatrix.relative P.val Q.val).log‖ ^ 2 = _
  rw [← hx', norm_regularMatrix_sq]

end Langlands.Shimura.AlgebraInvolution

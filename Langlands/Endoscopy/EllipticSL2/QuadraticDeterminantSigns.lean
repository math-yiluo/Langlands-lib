import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantComponents
import Langlands.Endoscopy.EllipticSL2.FinitePlaceTransfer
import Mathlib.Algebra.QuadraticAlgebra.BaseChange

/-! # Local orbit signs from the adelic determinant character -/

noncomputable section
open Langlands.Global Langlands.LocalClassField
open NumberField.InfinitePlace.Completion
open Matrix.SpecialLinearGroup (toGL)
open scoped TensorProduct MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
attribute [local instance] quadraticNumberField
open Langlands.Stabilization.Elliptic.SL2 (IdeleLabels)
local notation "sgn" => Langlands.Stabilization.Elliptic.SL2.sign

variable {K : Type} [Field K] [NumberField K] (d : K) [Fact (¬ IsSquare d)]

theorem sign_sq (q : IdeleLabels d) : sgn d q ^ 2 = 1 := by
  rcases sign_cases d q with h | h <;> rw [h] <;> norm_num

section Finite
variable (v : FinitePlace K)

/-- Tensor coordinates with the completion acting on the left. -/
def finiteCoordinates : (FiniteCompletion K v ⊗[K] Extension d) ≃ₐ[FiniteCompletion K v]
    Extension (FiniteSheets.radicand v d) :=
  (QuadraticAlgebra.baseChangeEquiv (FiniteCompletion K v) d 0).trans (by rw [map_zero])

theorem finiteNorm_range :
    (localTensorNorm (K := K) (L := Extension d) v).range = normSubgroup (FiniteSheets.radicand v d) := by
  let e := Units.mapEquiv (finiteCoordinates d v).toMulEquiv
  have he : ∀ x, Units.map (Algebra.norm (FiniteCompletion K v)) (e x) =
      localTensorNorm (K := K) (L := Extension d) v x :=
    fun x => Units.ext (Algebra.norm_eq_of_algEquiv (finiteCoordinates d v) x.val)
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, he x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨e.symm x, ?_⟩
    rw [← he, e.apply_symm_apply]

theorem finiteLabel_one_iff (x : (FiniteCompletion K v)ˣ) :
    finiteLabel d v x = 1 ↔ x ∈ normSubgroup (FiniteSheets.radicand v d) := by
  rw [finiteLabel_one, finiteNorm_range]

theorem sign_at_finite {x : (FiniteCompletion K v)ˣ} (hx : x ∉ normSubgroup (FiniteSheets.radicand v d)) :
    sgn d (finiteLabel d v x) = -1 :=
  (sign_cases d _).resolve_left (fun h => hx ((finiteLabel_one_iff d v x).mp
    ((sign_finiteLabel_one d v x).mp h)))

variable [Fact (¬ IsSquare (FiniteSheets.radicand v d))]

theorem sign_finiteLabel (x : (FiniteCompletion K v)ˣ) :
    sgn d (finiteLabel d v x) = normSign (Extension (FiniteSheets.radicand v d)) x := by
  classical
  change _ = if x ∈ normSubgroup (FiniteSheets.radicand v d) then 1 else -1
  split
  · exact (sign_finiteLabel_one d v x).mpr ((finiteLabel_one_iff d v x).mpr ‹_›)
  · exact sign_at_finite d v ‹_›

omit [Fact (¬ IsSquare d)] in
theorem classes_finite : LocalClasses (FiniteSheets.radicand v d) := by
  let : ValuativeRel (FiniteCompletion K v) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
    (CompletionPadic.topologicalData v).localField
  exact (localStatement.1 (FiniteCompletion K v) (FiniteSheets.radicand v d)).1

theorem finite_conjugator {z : Torus (FiniteSheets.radicand v d)} (hz : z.val.val.im ≠ 0)
    {δ : SL(2, FiniteCompletion K v)} (hδ : δ.val.trace = (embed _ z).val.trace)
    (g : Matrix.GeneralLinearGroup (Fin 2) (FiniteCompletion K v))
    (hg : g * toGL (embed _ z) * g⁻¹ = toGL δ) :
    sgn d (finiteLabel d v (Matrix.GeneralLinearGroup.det g)) = classSign z δ := by
  rw [sign_finiteLabel]
  exact ((((classes_finite d v).2 z hz).1 ⟨δ, hδ⟩).2 g hg).2.symm

end Finite

section Real
variable {I : Type*} (r : I ↪ RealPlace K) (i : I)

/-- Insert a real determinant using the chosen identification of its completion. -/
def realLabel : ℝˣ →* IdeleLabels d :=
  (infiniteLabel d (r i).val).comp
    (Units.map (ringEquivRealOfIsReal (r i).property).symm.toMonoidHom)

theorem realLabel_neg_one : realLabel d r i (-1) = infiniteLabel d (r i).val (-1) := by
  rw [realLabel, MonoidHom.comp_apply]
  congr 1
  ext
  simp

theorem sign_real_positive (x : ℝˣ) (hx : 0 < (x : ℝ)) : sgn d (realLabel d r i x) = 1 := by
  let y : ℝˣ := Units.mk0 _ (Real.sqrt_pos.mpr hx).ne'
  have hy : x = y ^ 2 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact (Real.sq_sqrt hx.le).symm)
  rw [hy, map_pow, map_pow, sign_sq]

variable [∀ j, Fact (¬ IsSquare (radicands r d j))]

theorem sign_realLabel (x : ℝˣ) :
    sgn d (realLabel d r i x) = normSign (Extension (radicands r d i)) x := by
  rw [(localStatement.2.1 _).2]
  split
  · exact sign_real_positive d r i x ‹_›
  · have hx : (x : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp ‹_›) x.ne_zero
    have hp : 0 < ((-x : ℝˣ) : ℝ) := neg_pos.mpr hx
    have he : x = -1 * (-x) := by simp
    rw [he, map_mul, realLabel_neg_one, map_mul, sign_at_real, sign_real_positive d r i _ hp, mul_one]

theorem real_conjugator {z : Torus (radicands r d i)} (hz : z.val.val.im ≠ 0)
    {δ : SL(2, ℝ)} (hδ : δ.val.trace = (embed _ z).val.trace)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (hg : g * toGL (embed _ z) * g⁻¹ = toGL δ) :
    sgn d (realLabel d r i (Matrix.GeneralLinearGroup.det g)) = classSign z δ := by
  rw [sign_realLabel]
  exact (((((localStatement.2.1 _).1).2 z hz).1 ⟨δ, hδ⟩).2 g hg).2.symm

end Real
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant

import Langlands.Representation.RealReductive.SphericalXiLocalization
import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.LeviGroup

/-! # Cartan length under parabolic projection -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology Pointwise

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

open Langlands.LinearLieGroup Langlands.Shimura
open scoped Matrix.Norms.L2Operator

namespace ParabolicPair

variable (P : ParabolicPair R)

private theorem length_log (g : G) : R.cartanLength g = Real.sqrt
    (involutionTraceForm R.dagger ((1/2 : ℝ) • R.logGram g) ((1/2 : ℝ) • R.logGram g) / 2) := by
  obtain ⟨e,he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k,X⟩, rfl⟩ := e.surjective g
  rw [he, cartanMap_apply, GlobalizationGroupLaw.logGram_mul_exp R, smul_smul,
    one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    ← R.cartanLength_exp_eq_sqrt_traceForm X]
  simpa using R.cartanLength_mul_exp_mul k 1 X

theorem length_levi (z : P.leviSubgroup) :
    P.leviGroup.cartanLength z = R.cartanLength z := by
  rw [length_log, length_log (R := R)]
  rfl

theorem length_zeroLevi (m : P.zeroLeviSubgroup) :
    P.zeroLevi.cartanLength m = R.cartanLength m := by
  rw [length_log, length_log (R := R)]
  rfl

theorem length_splitCoord (z : P.leviSubgroup) :
    R.cartanLength (P.splitPartExp (P.splitCoord z) : G) ≤ R.cartanLength z := by
  let X := P.leviLog z
  let Y := P.splitProj X
  have hy : Y ∈ P.splitPart := P.splitProj_mem X
  let y : R.pSpace := ⟨⟨Y, P.splitPart_le hy⟩, R.mem_pSpace.mpr (P.dagger_eq _ hy)⟩
  change R.cartanLength (R.exp (y : R.lieAlgebra)) ≤ _
  rw [R.cartanLength_exp_eq_sqrt_traceForm, length_log]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let B := involutionTraceForm R.dagger
  change B Y Y ≤ B X X
  have ho : B (X - Y) Y = 0 := P.involutionTraceForm_sub_splitProj X hy
  have h : 0 ≤ B (X - Y) (X - Y) := by
    by_cases h : X - Y = 0
    · simp [h]
    exact (involutionTraceForm_self_pos R.dagger_isPositive h).le
  have ho' : B Y (X - Y) = 0 := by rw [show B Y (X-Y) = B (X-Y) Y from involutionTraceForm_comm _ _ _,ho]
  simp only [map_sub, LinearMap.sub_apply] at h ho ho'
  linarith

open private complexRegularMatrixUnit complexRegularMatrix_injective exists_matrix_norm_comparison from
  Langlands.Representation.RealReductive.CartanLengthConjugation
open private cartanMatrixRadius_polar from Langlands.Representation.RealReductive.CartanLengthProduct

private theorem radius_bound (R : RealReductiveGroup A G) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ g : G,
      Real.exp (R.cartanLength g / D) ≤ R.cartanMatrixRadius g ∧
      R.cartanMatrixRadius g ≤ Real.exp (C * R.cartanLength g) := by
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain (_ | hNontrivial) := subsingleton_or_nontrivial A
  · refine ⟨1,1,one_pos,one_pos, fun g => ?_⟩
    have hz : R.cartanLength g = 0 := by
      rw [length_log, Subsingleton.elim (R.logGram g) 0]
      simp
    have hn (x : G) : ‖(complexRegularMatrixUnit R x).val‖ = 0 := by
      change ‖R.complexRegularMatrix (R.toUnits x : A)‖ = 0
      rw [Subsingleton.elim (R.toUnits x : A) 0, map_zero, norm_zero]
    rw [cartanMatrixRadius, hn g, hn g⁻¹, hz]
    simp
  let : Nonempty (Fin (Module.finrank ℝ A)) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨C,hC,D,hD,hComp⟩ := exists_matrix_norm_comparison R
  refine ⟨C,D,hC,hD,fun g => ?_⟩
  obtain ⟨⟨k,X⟩,rfl⟩ := e.surjective g
  have hl : R.cartanLength ((k : G) * R.exp (X : R.lieAlgebra)) =
      R.cartanLength (R.exp (X : R.lieAlgebra)) := by simpa using R.cartanLength_mul_exp_mul k 1 X
  rw [he, cartanMap_apply, cartanMatrixRadius_polar R k X, hl, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨(div_le_iff₀ hD).mpr (by rw [mul_comm]; exact (hComp X).2), (hComp X).1⟩

private theorem radius_project : ∃ B : ℝ, 1 ≤ B ∧ ∀ (z : P.leviSubgroup) (n : P.nilradicalSubgroup),
    R.cartanMatrixRadius z ≤ B * R.cartanMatrixRadius ((z : G) * n) := by
  let E := R.complexRegularMatrix.toLinearMap
  let T := (E.comp (P.leviProjection.comp E.leftInverse)).toContinuousLinearMap
  obtain ⟨a,ha,hT⟩ := T.bound
  let B := max 1 a
  have hB : 1 ≤ B := le_max_left ..
  have h (x : A) : ‖R.complexRegularMatrix (P.leviProjection x)‖ ≤ B * ‖R.complexRegularMatrix x‖ := by
    have he : T (E x) = E (P.leviProjection x) := by
      change E (P.leviProjection (E.leftInverse (E x))) = _
      rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (complexRegularMatrix_injective R))]
    exact (he ▸ hT (E x) : ‖E (P.leviProjection x)‖ ≤ a * ‖E x‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  refine ⟨B,hB,fun z n => ?_⟩
  have hz := P.toUnits_mem_leviUnits_iff.mpr z.property
  have hn := P.toUnits_mem_contractUnits_iff.mpr n.property
  have h1 := h (R.toUnits ((z : G) * n) : A)
  have h2 := h (R.toUnits ((z : G) * n)⁻¹ : A)
  rw [map_mul, P.leviProjection_mul hz hn] at h1
  rw [map_inv, map_mul, P.leviProjection_mul_inv hz hn, ← map_inv] at h2
  apply max_le (one_le_mul_of_one_le_of_one_le hB (R.one_le_cartanMatrixRadius _))
  apply max_le
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB))
    rw [← map_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB))
    rw [← map_mul, ← map_inv]
    exact (le_max_right _ _).trans (le_max_right _ _)

open XiLocalization

private theorem length_project : ∃ L : ℝ, 0 < L ∧ ∀ (z : P.leviSubgroup) (n : P.nilradicalSubgroup),
    1 + R.cartanLength z ≤ L * (1 + R.cartanLength ((n : G) * z)) := by
  obtain ⟨C,D,hC,hD,h⟩ := radius_bound R
  obtain ⟨B,hB,hp⟩ := P.radius_project
  have hlog := Real.log_nonneg hB
  refine ⟨1 + D * Real.log B + D * C, by positivity, fun z n => ?_⟩
  have he := (h (↑(z⁻¹) : G)).1
  have hineq := he.trans ((hp z⁻¹ n⁻¹).trans
    (mul_le_mul_of_nonneg_left (h _).2 (zero_le_one.trans hB)))
  rw [Subgroup.coe_inv, Subgroup.coe_inv, ← mul_inv_rev, length_inv, length_inv,
    ← Real.exp_log (zero_lt_one.trans_le hB), ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ hD] at hineq
  have hx := R.cartanLength_nonneg ((n : G) * z)
  nlinarith [mul_nonneg (mul_nonneg hD.le hlog) hx, mul_nonneg hD.le hC.le]

theorem length_separate : ∃ L : ℝ, 0 < L ∧ ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitPart)
    (n : P.nilradicalSubgroup),
    let a := (P.splitPartExp Y : G)
    let z := ((m : P.leviSubgroup) : G) * a
    1 + P.leviGroup.cartanLength m ≤ L * (1 + R.cartanLength ((n : G) * z)) ∧
    1 + R.cartanLength a ≤ L * (1 + R.cartanLength ((n : G) * z)) := by
  obtain ⟨L,hL,h⟩ := P.length_project
  obtain ⟨D,hD,hd⟩ := R.exists_cartanLength_mul_le
  refine ⟨(1 + 2 * D) * L, by positivity, fun m Y n => ?_⟩
  let z := (m : P.leviSubgroup) * P.splitPartExp Y
  have hm : ((m : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup := ⟨m.val.property,m.property⟩
  have ha := P.length_splitCoord z
  rw [show P.splitCoord z = Y from P.splitCoord_mul_splitPartExp hm Y] at ha
  have hb := hd (z : G) (P.splitPartExp Y : G)⁻¹
  rw [length_inv, show (z : G) * (P.splitPartExp Y : G)⁻¹ = ((m : P.leviSubgroup) : G)
    from mul_inv_cancel_right _ _] at hb
  dsimp only
  rw [P.length_levi, mul_assoc (1 + 2 * D)]
  have hz := R.cartanLength_nonneg z
  have h' := mul_le_mul_of_nonneg_left (h z n) (show 0 ≤ 1 + 2 * D by positivity)
  constructor <;> refine le_trans ?_ h' <;> nlinarith

end ParabolicPair
end Langlands.RealReductive

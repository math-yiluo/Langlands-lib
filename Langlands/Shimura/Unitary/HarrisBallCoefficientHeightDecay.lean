import Langlands.Shimura.Unitary.HarrisBallCoefficientExponentialDecay
import Langlands.Shimura.Unitary.HarrisBallCoefficientLp
import Langlands.Shimura.Unitary.HarrisEllipticOrbitalBall

/-! # Pointwise height decay of square-integrable ball coefficients -/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.FiniteVectors Langlands.Archimedean
open Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "a" => harrisBallBoost I d r
local notation "x₀" => harrisBallOrigin (r + 1)

private theorem harrisBallRadius_nonneg (z : HarrisNegativeBall (r + 1)) :
    0 ≤ harrisBallRadius z :=
  Real.artanh_nonneg (Real.sqrt_nonneg _)

private theorem exists_mul_boost_mul (g : G) :
    ∃ k₁ k₂ : K, g = (k₁ : G) * a (harrisBallRadius (g • x₀)) * (k₂ : G) := by
  obtain ⟨k₁, hk₁⟩ := exists_harrisCompact_smul_boost_origin (I := I) (d := d) (g • x₀)
  let l := (k₁ : G) * a (harrisBallRadius (g • x₀))
  have hl : l • x₀ = g • x₀ := by
    rw [show l = (k₁ : G) * a (harrisBallRadius (g • x₀)) by rfl, mul_smul, hk₁]
  have hk : l⁻¹ * g ∈ K := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff, mul_smul, ← hl, inv_smul_smul]
  exact ⟨k₁, ⟨l⁻¹ * g, hk⟩, (mul_inv_cancel_left l g).symm⟩

omit [Fintype I] in
private theorem matrix_height_le_exp (g : G) :
    harrisRankOneSquaredHeight (harrisUnitaryMatrix g d) ≤
      ((r : ℝ) + 5) * Real.exp (2 * harrisBallRadius (g • x₀)) := by
  let z := g • x₀
  let t := harrisBallRadius z
  let M := harrisUnitaryMatrix g d
  let δ := Complex.normSq (M (Fin.last (r + 1)) (Fin.last (r + 1)))
  have hM := harrisUnitaryMatrix_preserves_signature g
  have hcol := sum_normSq_col_last hM
  have hδ : 0 < δ := by
    have hn : 0 ≤ ∑ i : Fin (r + 1), Complex.normSq (M i.castSucc (Fin.last (r + 1))) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    change (∑ i : Fin (r + 1), Complex.normSq (M i.castSucc (Fin.last (r + 1)))) - δ = -1 at hcol
    linarith
  have hz : (1 - harrisBallNormSq z.val) * δ = 1 := by
    change (1 - harrisBallNormSq (g • x₀).val) * δ = 1
    simp only [harrisBall_smul_val, harrisBallOrigin, harrisBallNormSq, harrisBallCoordinates_zero_apply,
      map_div₀, ← Finset.sum_div]
    change (1 - (∑ i : Fin (r + 1), Complex.normSq (M i.castSucc (Fin.last (r + 1)))) / δ) * δ = 1
    change (∑ i : Fin (r + 1), Complex.normSq (M i.castSucc (Fin.last (r + 1)))) - δ = -1 at hcol
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
    linarith
  have hnorm : 0 ≤ harrisBallNormSq z.val := harrisBallNormSq_nonneg _
  have hlt : harrisBallNormSq z.val < 1 := z.property
  have htanh : Real.tanh t = Real.sqrt (harrisBallNormSq z.val) :=
    Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg (harrisBallNormSq z.val)],
      by simpa using (Real.sqrt_lt_sqrt_iff hnorm).mpr hlt⟩
  have hcosh : (1 - harrisBallNormSq z.val) * Real.cosh t ^ 2 = 1 := by
    rw [← Real.sq_sqrt hnorm, ← htanh, Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ (Real.cosh_pos t).ne')]
    exact Real.cosh_sq_sub_sinh_sq t
  have hδeq : δ = Real.cosh t ^ 2 :=
    mul_left_cancel₀ (sub_pos.mpr hlt).ne' (hz.trans hcosh.symm)
  have ht : 0 ≤ t := harrisBallRadius_nonneg z
  have hce : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  have he2 : 1 ≤ Real.exp (2 * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hdle : δ ≤ Real.exp (2 * t) := by
    rw [hδeq, two_mul, Real.exp_add, ← sq]
    exact (sq_le_sq₀ (Real.cosh_pos t).le (Real.exp_pos t).le).mpr hce
  rw [harrisRankOneSquaredHeight_eq hM]
  change 4 * δ + (↑(r + 1) : ℝ) - 3 ≤ ((r : ℝ) + 5) * Real.exp (2 * t)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr he2)]

section Coefficients

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup V] [Module ℂ V]
  (U : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "ρ" => normCompactRepresentation K U
local notation "N" => positiveCoinvariantSpan (π.comp (harrisWittLie d r))

variable (hU : ∀ (g : HarrisUnitaryGroup (r + 2) I d) (x y : E),
  inner ℂ (U g x) (U g y) = inner ℂ x y)

include hU in
omit [Fintype I] in
private theorem norm_action_eq (g : G) (x : E) : ‖U g x‖ = ‖x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hU]

include hU in
omit [Fintype I] in
private theorem inner_action_cartan (k₁ k₂ : K) (g : G) (x y : E) :
    inner ℂ x (U ((k₁ : G) * g * (k₂ : G)) y) =
      inner ℂ (U ((k₁ : G)⁻¹) x) (U g (U (k₂ : G) y)) := by
  have hmul (p q : G) (v : E) : U (p * q) v = U p (U q v) := by
    rw [map_mul]
    rfl
  have hx : U (k₁ : G) (U ((k₁ : G)⁻¹) x) = x := by
    rw [← hmul, mul_inv_cancel, map_one]
    rfl
  rw [hmul, hmul]
  simpa only [hx] using hU (k₁ : G) (U ((k₁ : G)⁻¹) x) (U g (U (k₂ : G) y))

include hU in
private theorem exists_boostCoefficientBound
    (η : ℝ) (hη : 0 < η)
    (hdec : ∀ x y, HasHalfLineExponentialDecayAtRate η (harrisBallNormalizedCoefficientMap U j y x))
    (hsurj : ∀ x, IsFiniteVector ρ x → ∃ z, j z = x) :
    ∀ x y : E, IsFiniteVector ρ x → IsFiniteVector ρ y →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
        ‖inner ℂ x (U (a t) y)‖ ≤ B * Real.exp (-(((r : ℝ) + 1 + η) * t)) := by
  intro x y hx hy
  obtain ⟨x', rfl⟩ := hsurj x hx
  obtain ⟨y', rfl⟩ := hsurj y hy
  obtain ⟨B, hB, hbound⟩ := hdec x' y'
  let s := (r : ℝ) + 1 + η
  have hs : 0 < s := by dsimp [s]; positivity
  let C := (‖j x'‖ * ‖j y'‖) * Real.exp s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B + C, add_nonneg hB hC, fun t ht => ?_⟩
  by_cases ht₁ : 1 ≤ t
  · have hh := hbound t ht₁
    simp only [harrisBallNormalizedCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, exponentialDamp,
      neg_neg, harrisBallCoefficient, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_inner_symm (U (a t) (j y')) (j x')] at hh
    have h := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(((r + 1 : ℕ) : ℝ) * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_left_comm,
      ← Real.exp_add] at h
    push_cast at h
    rw [show -(((r : ℝ) + 1) * t) + -η * t = -(s * t) by dsimp [s]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (Real.exp_pos _).le)
  · have h := norm_inner_le_norm (𝕜 := ℂ) (j x') (U (a t) (j y'))
    rw [norm_action_eq U hU] at h
    have hs' : -s ≤ -(s * t) := by
      linarith [mul_nonneg hs.le (sub_nonneg.mpr (le_of_not_ge ht₁))]
    calc
      _ ≤ ‖j x'‖ * ‖j y'‖ := h
      _ = C * Real.exp (-s) := by
        rw [show C = (‖j x'‖ * ‖j y'‖) * Real.exp s from rfl, mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (B + C) * Real.exp (-(s * t)) := by
        exact mul_le_mul (le_add_of_nonneg_left hB) (Real.exp_le_exp.mpr hs')
          (Real.exp_pos _).le (add_nonneg hB hC)

include hU in
private theorem exists_CartanCoefficientBound
    (s : ℝ) (hrad : ∀ x y : E, IsFiniteVector ρ x → IsFiniteVector ρ y →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
        ‖inner ℂ x (U (a t) y)‖ ≤ B * Real.exp (-(s * t))) :
    ∀ x y : E, IsFiniteVector ρ x → IsFiniteVector ρ y →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G,
        ‖inner ℂ x (U g y)‖ ≤ B * Real.exp (-(s * harrisBallRadius (g • x₀))) := by
  intro x y hx hy
  obtain ⟨X, hX, hxX⟩ := (isFiniteVector_iff ρ x).mp hx
  obtain ⟨Y, hY, hyY⟩ := (isFiniteVector_iff ρ y).mp hy
  let b := stdOrthonormalBasis ℂ X.toSubmodule
  let c := stdOrthonormalBasis ℂ Y.toSubmodule
  have HB (i : Fin (Module.finrank ℂ X.toSubmodule)) (j : Fin (Module.finrank ℂ Y.toSubmodule)) :=
    hrad (b i : E) (c j : E) (isFiniteVector_of_mem ρ X (b i).property)
      (isFiniteVector_of_mem ρ Y (c j).property)
  choose B hB hbound using HB
  let M := (‖x‖ * ‖y‖) * ∑ i, ∑ j, B i j
  refine ⟨M, mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j), fun g => ?_⟩
  let t := harrisBallRadius (g • x₀)
  obtain ⟨k₁, k₂, hk⟩ := exists_mul_boost_mul g
  let x' : X.toSubmodule :=
    ⟨U ((k₁ : G)⁻¹) x, X.apply_mem_toSubmodule k₁⁻¹ hxX⟩
  let y' : Y.toSubmodule :=
    ⟨U (k₂ : G) y, Y.apply_mem_toSubmodule k₂ hyY⟩
  have hnX : ‖x'‖ = ‖x‖ := norm_action_eq U hU _ _
  have hnY : ‖y'‖ = ‖y‖ := norm_action_eq U hU _ _
  change ‖inner ℂ x (U g y)‖ ≤ M * Real.exp (-(s * t))
  rw [hk, inner_action_cartan U hU]
  change ‖inner ℂ (x' : E) (U (a t) (y' : E))‖ ≤ _
  have hexpand :
      inner ℂ (x' : E) (U (a t) (y' : E)) =
        ∑ i, ∑ j, (star ⟪b i, x'⟫_ℂ * ⟪c j, y'⟫_ℂ) * ⟪(b i : E), U (a t) (c j : E)⟫_ℂ := by
    calc
      _ = inner ℂ ((∑ i, ⟪b i, x'⟫_ℂ • b i : X.toSubmodule) : E)
          (U (a t) ((∑ j, ⟪c j, y'⟫_ℂ • c j : Y.toSubmodule) : E)) := by
        rw [b.sum_repr', c.sum_repr']
      _ = _ := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_inner,
          inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ac_rfl
  rw [hexpand]
  calc
    _ ≤ ∑ i, ∑ j, ‖(star ⟪b i, x'⟫_ℂ * ⟪c j, y'⟫_ℂ) * ⟪(b i : E), U (a t) (c j : E)⟫_ℂ‖ := by
      apply (norm_sum_le ..).trans
      exact Finset.sum_le_sum fun i _ => norm_sum_le ..
    _ ≤ ∑ i, ∑ j, (‖x‖ * ‖y‖) * (B i j * Real.exp (-(s * t))) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hxi : ‖⟪b i, x'⟫_ℂ‖ ≤ ‖x‖ := by
        exact (norm_inner_le_norm (𝕜 := ℂ) (b i) x').trans_eq (by
          rw [b.orthonormal.norm_eq_one i, one_mul, hnX])
      have hyj : ‖⟪c j, y'⟫_ℂ‖ ≤ ‖y‖ := by
        exact (norm_inner_le_norm (𝕜 := ℂ) (c j) y').trans_eq (by
          rw [c.orthonormal.norm_eq_one j, one_mul, hnY])
      simp only [norm_mul, norm_star]
      exact mul_le_mul (mul_le_mul hxi hyj (norm_nonneg _) (norm_nonneg _))
        (hbound i j t (harrisBallRadius_nonneg (g • x₀))) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      dsimp [M]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]

/-- In the ball model, square-integrable coefficients have strictly faster
height decay than the threshold with exponent `-(r+1)/2`. -/
def HarrisBallCoefficientHeightDecayStatement : Prop :=
  ∀ [FiniteDimensional ℂ (V ⧸ N)],
    (∀ (g : G) (x y : E), inner ℂ (U g x) (U g y) = inner ℂ x y) →
    HarrisUnitaryDifferentiates U j π →
    (∀ x, IsFiniteVector ρ x → ∃ z, j z = x) →
    (∀ x y, MemLp (fun t => harrisBallCoefficient U j t x y) 2 (harrisBallRadialMeasure (r + 1))) →
    ∃ η : ℝ, 0 < η ∧ ∀ x y : E, IsFiniteVector ρ x → IsFiniteVector ρ y →
      ∃ B : ℝ, 0 < B ∧ ∀ g : G,
        ‖inner ℂ x (U g y)‖ ≤
          B * harrisRankOneSquaredHeight (harrisUnitaryMatrix g d) ^ (-(((r : ℝ) + 1 + η) / 2))

theorem harrisBallCoefficientHeightDecay : HarrisBallCoefficientHeightDecayStatement U j π := by
  intro _ hU hd hsurj hradial
  obtain ⟨η, hη, hdec⟩ := harrisBallNormalizedCoefficientExponentialDecay U j π hU hd hradial
  let s := (r : ℝ) + 1 + η
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨η, hη, fun x y hx hy => ?_⟩
  obtain ⟨B, hB, hbound⟩ := exists_CartanCoefficientBound U hU s
    (exists_boostCoefficientBound U j hU η hη hdec hsurj) x y hx hy
  let c := (r : ℝ) + 5
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨(B + 1) * c ^ (s / 2), mul_pos (by linarith) (Real.rpow_pos_of_pos hc _), fun g => ?_⟩
  let H := harrisRankOneSquaredHeight (harrisUnitaryMatrix g d)
  let t := harrisBallRadius (g • x₀)
  have hH : 0 < H := by
    have h := sum_normSq_col_last (harrisUnitaryMatrix_preserves_signature g)
    have hn : 0 ≤ ∑ i : Fin (r + 1), Complex.normSq
        (harrisUnitaryMatrix g d i.castSucc (Fin.last (r + 1))) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hn' := harrisRankOneSquaredHeight_eq (harrisUnitaryMatrix_preserves_signature g)
    change H = _ at hn'
    linarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
  have hpower := Real.rpow_le_rpow_of_nonpos hH (matrix_height_le_exp g) (show -(s / 2) ≤ 0 by linarith)
  change (c * Real.exp (2 * t)) ^ (-(s / 2)) ≤ H ^ (-(s / 2)) at hpower
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul,
    show 2 * t * -(s / 2) = -(s * t) by ring] at hpower
  have he : Real.exp (-(s * t)) ≤ c ^ (s / 2) * H ^ (-(s / 2)) := by
    have hh := mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg hc.le (s / 2))
    rwa [← mul_assoc, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul] at hh
  calc
    _ ≤ B * Real.exp (-(s * t)) := hbound g
    _ ≤ (B + 1) * (c ^ (s / 2) * H ^ (-(s / 2))) :=
      mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith)
    _ = _ := by rw [mul_assoc]

end Coefficients

end Langlands.Shimura

import Langlands.Global.AdelicEisensteinWeakConstantTermRemainderStatement
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction

/-! # Common bounds for the weak constant term and the remainder -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors

section Order

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {j : T₀ ⟶ T} {J : Set (characterLattice T)} {δ ε : ℝ}
  {f : AdelicGroupPoints F G → ℂ} {m m' : ℕ}

/-- A cone shift equation also has any larger order, by adding zero roots. -/
theorem HasConeShiftEquations.mono_order (h : HasConeShiftEquations F G T i ν T₀ j J δ ε m f)
    (hle : m ≤ m') : HasConeShiftEquations F G T i ν T₀ j J δ ε m' f := by
  induction hle with
  | refl => exact h
  | @step d _ hd =>
    intro a hJ hα hcone
    obtain ⟨w, hw, hpoly⟩ := hd a hJ hα hcone
    refine ⟨Fin.snoc w 0, fun k => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last, norm_zero]
        exact fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      · simpa only [Fin.snoc_castSucc] using hw l
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact UnitaryExponent.isTranslationPolynomialSolution_mul_right hpoly _

end Order

section Bound

variable {X Y : Type} [TopologicalSpace X] {κ : Type} [Fintype κ]
  (S : Set X) (U : Set Y) (sig mod : Y → ℝ)

/-- A uniform bound for the constant term and separate bounds for the weak basis
functions give a bound for the difference on a compact parameter set. The same
larger degree and constant bound the individual basis functions and the difference. -/
def WeakRemainderPolynomialBoundStatement : Prop :=
  (∀ y ∈ U, 1 ≤ sig y) → (∀ y ∈ U, 0 ≤ mod y) →
  ∀ (c : κ → X → ℂ) (f : X → Y → ℂ) (Φ : κ → X → Y → ℂ) (m₀ m₁ m₂ : ℕ) (B₀ B₁ : ℝ),
    IsCompact S → (∀ q, Continuous (c q)) →
    (∀ x ∈ S, ∀ y ∈ U, ‖f x y‖ ≤ B₀ * mod y * sig y ^ m₀) →
    (∀ q, ∀ x ∈ S, ∀ y ∈ U, ‖Φ q x y‖ ≤ B₁ * mod y * sig y ^ m₁) →
    ∃ (m : ℕ) (B : ℝ), m₂ ≤ m ∧ 0 ≤ B ∧
      (∀ q, ∀ x ∈ S, ∀ y ∈ U, ‖Φ q x y‖ ≤ B * mod y * sig y ^ m) ∧
      ∀ x ∈ S, ∀ y ∈ U, ‖f x y - ∑ q, c q x * Φ q x y‖ ≤ B * mod y * sig y ^ m

theorem weakRemainderPolynomialBound : WeakRemainderPolynomialBoundStatement (κ := κ) S U sig mod := by
  classical
  intro hsig hmod c f Φ m₀ m₁ m₂ B₀ B₁ hS hc hf hΦ
  have hbc (q : κ) := hS.exists_bound_of_continuousOn (hc q).continuousOn
  choose A hA using hbc
  let m := max m₂ (max m₀ m₁)
  have hm₀ : m₀ ≤ m := (le_max_left m₀ m₁).trans (le_max_right m₂ _)
  have hm₁ : m₁ ≤ m := (le_max_right m₀ m₁).trans (le_max_right m₂ _)
  let B := |B₀| + |B₁| + (∑ q, |A q| * |B₁|)
  have hsum0 : 0 ≤ ∑ q, |A q| * |B₁| :=
    Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₁ : |B₁| ≤ B := by
    dsimp only [B]
    linarith [abs_nonneg B₀]
  have hraise (B' : ℝ) {d : ℕ} (hd : d ≤ m) {y : Y} (hy : y ∈ U) :
      B' * mod y * sig y ^ d ≤ |B'| * mod y * sig y ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (hmod y hy))
      (pow_le_pow_right₀ (hsig y hy) hd)
      (pow_nonneg (zero_le_one.trans (hsig y hy)) _) (mul_nonneg (abs_nonneg _) (hmod y hy))
  refine ⟨m, B, le_max_left _ _, hB, fun q x hx y hy => ?_, fun x hx y hy => ?_⟩
  · exact ((hΦ q x hx y hy).trans (hraise B₁ hm₁ hy)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₁ (hmod y hy))
        (pow_nonneg (zero_le_one.trans (hsig y hy)) _))
  · let W := mod y * sig y ^ m
    have hW : 0 ≤ W := mul_nonneg (hmod y hy) (pow_nonneg (zero_le_one.trans (hsig y hy)) _)
    have hterm (q : κ) : ‖c q x * Φ q x y‖ ≤ (|A q| * |B₁|) * W := by
      rw [norm_mul, mul_assoc]
      refine mul_le_mul ((hA q x hx).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
      simpa only [W, mul_assoc] using (hΦ q x hx y hy).trans (hraise B₁ hm₁ hy)
    have hf' : ‖f x y‖ ≤ |B₀| * W := by
      simpa only [W, mul_assoc] using (hf x hx y hy).trans (hraise B₀ hm₀ hy)
    calc
      _ ≤ ‖f x y‖ + ∑ q, ‖c q x * Φ q x y‖ :=
        (norm_sub_le ..).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ |B₀| * W + ∑ q, (|A q| * |B₁|) * W :=
        add_le_add hf' (Finset.sum_le_sum fun q _ => hterm q)
      _ = (|B₀| + ∑ q, |A q| * |B₁|) * W := by rw [add_mul, Finset.sum_mul]
      _ ≤ B * mod y * sig y ^ m := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hW
        dsimp only [B]
        linarith [abs_nonneg B₁]

end Bound

end Langlands.Global

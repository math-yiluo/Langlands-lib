import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussAbsoluteExponent

/-! # The absolute exponent of the root-power Hecke character in the Gauss sum expansion -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open scoped NumberField NNReal

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

variable {K : Type u} [Field K] [NumberField K] {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n]

/-- The relation between `φ` and the root-power Hecke character `χ` at the places of `S` and at
infinity, as on p. 131: on `n`-th powers, `φ` is `χ⁻¹ |·|^{-n}`. -/
def IsRootPowerRelation (φ : KPGaussSeriesCharacter K S n) (χ : HeckeCharacter K) : Prop :=
  ∀ (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
    (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ),
    (φ.localCharacter (fun v => ⟨a v ^ n, mem_unitsPow.mpr ⟨a v, rfl⟩⟩,
        fun w => ⟨b w ^ n, mem_unitsPow.mpr ⟨b w, rfl⟩⟩) : ℂ) =
      (∏ v : ↥S, ((χ.finiteComponent v.val (a v))⁻¹ : ℂˣ) *
          ((‖((a v : (FiniteCompletion K v.val)ˣ) : FiniteCompletion K v.val)‖ ^
            (-(n : ℤ)) : ℝ) : ℂ)) *
        ∏ w : InfinitePlace K, ((χ.infiniteComponent w (b w))⁻¹ : ℂˣ) *
          ((‖((b w : (InfiniteCompletion K w)ˣ) : InfiniteCompletion K w)‖ ^
            (-((n * w.mult : ℕ) : ℤ)) : ℝ) : ℂ)

private theorem pow_rpow_div' {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : (n : ℝ) ≠ 0) (t : ℝ) :
    ((y ^ n) ^ (t / n) : ℝ) = y ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, mul_div_cancel₀ t hn]

/-- If `|χ| = |·|^t`, then `φ` has absolute exponent `(t + n) / n`. -/
theorem hasAbsoluteExponent_of_rootPower (φ : KPGaussSeriesCharacter K S n)
    {χ : HeckeCharacter K} (hφ : IsRootPowerRelation φ χ) (t : ℝ)
    (ht : ∀ x : IdeleClasses K,
      ‖(χ x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ t) :
    φ.HasAbsoluteExponent ((t + n) / n) := by
  classical
  intro a
  choose b hb using fun v : ↥S => mem_unitsPow.mp (a.1 v).property
  choose c hc using fun w : InfinitePlace K => mem_unitsPow.mp (a.2 w).property
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ha : a = ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) :=
    Prod.ext (funext fun v => Subtype.ext (hb v).symm) (funext fun w => Subtype.ext (hc w).symm)
  rw [ha]
  have hrhs : kpGaussLocalAbsoluteValue ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) =
      (∏ v : ↥S, ‖(b v : FiniteCompletion K v.val)‖ ^ n) *
        ∏ w : InfinitePlace K, (‖(c w : InfiniteCompletion K w)‖ ^ w.mult) ^ n := by
    rw [kpGaussLocalAbsoluteValue]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by simp [Units.val_pow_eq_pow_val, norm_pow]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
      simp [Units.val_pow_eq_pow_val, norm_pow]
  have hbpos : ∀ v : ↥S, 0 < ‖(b v : FiniteCompletion K v.val)‖ :=
    fun v => norm_pos_iff.mpr (b v).ne_zero
  have hcpos : ∀ w : InfinitePlace K, 0 < ‖(c w : InfiniteCompletion K w)‖ ^ w.mult :=
    fun w => pow_pos (norm_pos_iff.mpr (c w).ne_zero) _
  rw [hφ b c, hrhs, norm_mul, norm_prod, norm_prod, Real.rpow_eq_pow,
    Real.mul_rpow (Finset.prod_nonneg fun v _ => (pow_pos (hbpos v) n).le)
      (Finset.prod_nonneg fun w _ => (pow_pos (hcpos w) n).le),
    ← Real.finsetProd_rpow _ _ (fun v _ => (pow_pos (hbpos v) n).le),
    ← Real.finsetProd_rpow _ _ (fun w _ => (pow_pos (hcpos w) n).le)]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, KPRankTwoGaussHecke.norm_finiteComponent_eq_rpow χ t ht, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (zpow_pos (hbpos v) _), ← Real.rpow_intCast,
      ← neg_div, pow_rpow_div' (hbpos v) hn, ← Real.rpow_neg (hbpos v).le,
      ← Real.rpow_add (hbpos v)]
    congr 1
    push_cast
    field_simp
    ring
  · refine Finset.prod_congr rfl fun w _ => ?_
    have hc0 : 0 < ‖(c w : InfiniteCompletion K w)‖ := norm_pos_iff.mpr (c w).ne_zero
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, KPRankTwoGaussHecke.norm_infiniteComponent_eq_rpow χ t ht, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (zpow_pos hc0 _), ← neg_div, pow_rpow_div' (hcpos w) hn,
      ← Real.rpow_neg (hcpos w).le]
    have hz : (‖(c w : InfiniteCompletion K w)‖ ^ (-((n * w.mult : ℕ) : ℤ)) : ℝ) =
        (‖(c w : InfiniteCompletion K w)‖ ^ w.mult) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [hz, ← Real.rpow_add (hcpos w)]
    congr 1
    field_simp
    ring

/-- The exponent of the absolute value of the root-power Hecke character: `t = n (σ(φ) - 1)`. -/
theorem exponent_eq (φ : KPGaussSeriesCharacter K S n) {χ : HeckeCharacter K}
    (hφ : IsRootPowerRelation φ χ) {σφ : ℝ} (hσ : φ.HasAbsoluteExponent σφ) (t : ℝ)
    (ht : ∀ x : IdeleClasses K,
      ‖(χ x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ t) :
    t = n * (σφ - 1) := by
  have h := KPRankTwoGaussHecke.hasAbsoluteExponent_unique φ hσ
    (hasAbsoluteExponent_of_rootPower φ hφ t ht)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [h]
  field_simp
  ring

/-- The absolute value of the root-power Hecke character on ideles. -/
theorem norm_onIdeles_eq (φ : KPGaussSeriesCharacter K S n) {χ : HeckeCharacter K}
    (hφ : IsRootPowerRelation φ χ) {σφ : ℝ} (hσ : φ.HasAbsoluteExponent σφ) (x : Ideles K) :
    ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ ((n : ℝ) * (σφ - 1)) := by
  obtain ⟨t, ht⟩ := KPRankTwoGaussHecke.exists_norm_eq_ideleClass_rpow χ
  rw [← exponent_eq φ hφ hσ t ht]
  exact ht (ideleClassMap K x)

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

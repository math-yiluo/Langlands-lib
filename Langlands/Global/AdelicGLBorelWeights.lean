import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Global.AdelicGLCompactIwasawa
import Langlands.Group.GL.SingletonBlocks
import Mathlib.Order.Interval.Finset.Fin

/-! # Diagonal weights and compact norm-one representatives for the adelic Borel -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open NumberField Langlands.GeneralLinear AdelicBlockDeterminantCharacter
open scoped NNReal

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

/-- The half-sum of the positive roots for the upper triangular Borel of `GL(r)`. -/
def borelRho (i : Fin r) : ℝ :=
  ((r : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

theorem borelRho_sub_of_succ {i j : Fin r} (h : j.val = i.val + 1) :
    borelRho r i - borelRho r j = 1 := by
  have h' : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h
  unfold borelRho
  linarith

/-- The sum of the positive root evaluations is the pairing with twice `borelRho`. -/
theorem sum_positiveRoots (x : Fin r → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j)) = ∑ i, (2 * borelRho r i) * x i := by
  have hswap : (∑ i, ∑ j ∈ Finset.Ioi i, x j) = ∑ j, ∑ i ∈ Finset.Iio j, x j :=
    Finset.sum_comm' (by simp)
  simp_rw [Finset.sum_sub_distrib]
  rw [hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi, Fin.card_Iio, borelRho]
  have hi : i.val ≤ r - 1 := by omega
  have hr : 1 ≤ r := by omega
  rw [Nat.cast_sub hi, Nat.cast_sub hr, Nat.cast_one]
  ring

/-- The diagonal matrix with the given idele entries, as an element of the adelic Borel. -/
def borelDiagonal (t : Fin r → Ideles F) : upperTriangularSubgroup r (Adeles F) :=
  ⟨GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles F) t, Matrix.blockTriangular_diagonal _⟩

@[simp] theorem upperTriangularDiagonal_borelDiagonal (t : Fin r → Ideles F) (i : Fin r) :
    upperTriangularDiagonal F r (borelDiagonal F r t) i = t i := by
  apply Units.ext
  exact Matrix.diagonal_apply_eq _ i

theorem norm_parabolicHalfCharacter_borelDiagonal (t : Fin r → Ideles F) :
    ‖(parabolicHalfCharacter F (BlockShape.singletons r)
      ⟨(borelDiagonal F r t : AdelicGL F r),
        (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal F r t).2⟩ : ℂ)‖ =
      ∏ i, ((IdeleAbsoluteValue.full F (t i) : ℝ≥0) : ℝ) ^ borelRho r i := by
  let m := BlockShape.singletonLevi (Adeles F) t
  have hm : (BlockShape.singletons r).leviInParabolic (Adeles F) m =
      ⟨(borelDiagonal F r t : AdelicGL F r),
        (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal F r t).2⟩ := by
    apply Subtype.ext
    apply Units.ext
    exact BlockShape.leviEmbedding_singletonLevi_val (Adeles F) t
  let a (i : Fin r) : ℝ := ((IdeleAbsoluteValue.full F (t i) : ℝ≥0) : ℝ)
  have ha (i : Fin r) : 0 < a i := NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full F (t i)).ne_zero)
  have hdet (i : Fin r) :
      determinantNorm F ((BlockShape.singletons r).size i) (m i) =
        IdeleAbsoluteValue.full F (t i) := by
    change determinantNorm F 1 (AdelicGL.scalar F 1 (t i)) = _
    rw [determinantNorm_scalar, pow_one]
  have hchar : ((leviCharacter F (BlockShape.singletons r) m : ℝ≥0) : ℝ) =
      ∏ i, ∏ j ∈ Finset.Ioi i, a i / a j := by
    rw [leviCharacter_apply]
    simp only [BlockShape.singletons_size, hdet, pow_one]
    simp only [Units.coe_prod, NNReal.coe_prod, Units.val_div_eq_div_val, NNReal.coe_div]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr
    · ext j
      simp
    · intro j _
      rfl
  rw [← hm, parabolicHalfCharacter_section, coe_leviHalfCharacter, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.coe_sqrt, hchar, Real.sqrt_eq_rpow]
  change (∏ i, ∏ j ∈ Finset.Ioi i, a i / a j) ^ (1 / 2 : ℝ) = ∏ i, a i ^ borelRho r i
  have hpos : 0 < ∏ i, ∏ j ∈ Finset.Ioi i, a i / a j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => div_pos (ha i) (ha j)
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hpos _)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _)
  rw [Real.log_rpow hpos, Real.log_prod (fun i _ =>
    (Finset.prod_pos fun j _ => div_pos (ha i) (ha j)).ne'),
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) _).ne')]
  simp_rw [Real.log_prod (fun j _ => (div_pos (ha _) (ha j)).ne'),
    Real.log_div (ha _).ne' (ha _).ne', Real.log_rpow (ha _)]
  rw [sum_positiveRoots, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The norm-one idele class group supplies compact remainders after removing a
rational factor and a positive `n`-th power with the original idele norm. -/
theorem exists_isCompact_idele_power_remainders (n : ℕ) [NeZero n] :
    ∃ C : Set (Ideles F), IsCompact C ∧
      ∀ x : Ideles F, ∃ a : Fˣ, ∃ s q : Ideles F, q ∈ C ∧
        x = diagonalUnits F a * s ^ n * q ∧
        IdeleAbsoluteValue.full F (s ^ n) = IdeleAbsoluteValue.full F x := by
  obtain ⟨C, hC, _, hcover⟩ := NormOneIdeleClass.exists_isCompact_fundamentalSet F
  refine ⟨C, hC, fun x => ?_⟩
  let u := Units.map (NNReal.rpowMonoidHom (n : ℝ)⁻¹) (IdeleAbsoluteValue.full F x)
  have hu : u ^ n = IdeleAbsoluteValue.full F x := by
    apply Units.ext
    change (((IdeleAbsoluteValue.full F x : ℝ≥0) ^ ((n : ℝ)⁻¹)) ^ n) = _
    rw [← NNReal.rpow_mul_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
      NNReal.rpow_one]
  let s := IdeleAbsoluteValue.normSection F u
  have hs : IdeleAbsoluteValue.full F (s ^ n) = IdeleAbsoluteValue.full F x := by
    rw [map_pow, show IdeleAbsoluteValue.full F s = u from IdeleAbsoluteValue.full_normSection F u, hu]
  have hx : (s ^ n)⁻¹ * x ∈ NormOneIdeleClass.normOneIdeles F := by
    change IdeleAbsoluteValue.full F ((s ^ n)⁻¹ * x) = 1
    rw [map_mul, map_inv, hs, inv_mul_cancel]
  obtain ⟨a, ha⟩ := hcover _ hx
  refine ⟨a⁻¹, s, diagonalUnits F a * ((s ^ n)⁻¹ * x), ha, ?_, hs⟩
  rw [map_inv, ← mul_assoc, ← mul_assoc, mul_right_comm _ (s ^ n) (diagonalUnits F a)]
  simp

end Langlands.Global.PrimitiveAdelicHeight

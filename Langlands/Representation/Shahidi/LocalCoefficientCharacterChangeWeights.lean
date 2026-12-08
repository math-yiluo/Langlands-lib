import Langlands.Representation.Shahidi.LocalCoefficientCharacterChangeGeometry

/-! # Determinant and measure weights for the two Jacquet integrals -/

noncomputable section

namespace Langlands.Shahidi.LocalCoefficientCharacterChange

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg
open scoped NNReal

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The factor on the rectangular Haar measure under diagonal conjugation.
The row rank is `m + 1`. -/
def rectangularScale (a : F.Carrierˣ) (m n : ℕ) : ℝ≥0 :=
  (T.determinantNorm (m + 1) (raisedDiagonal a m (n + 1))⁻¹ : ℝ≥0) ^ (n + 1) /
    (T.determinantNorm (n + 1) (characterChangeElement a n)⁻¹ : ℝ≥0) ^ (m + 1)

theorem rectangularScale_pos (a : F.Carrierˣ) (m n : ℕ) : 0 < rectangularScale T a m n :=
  div_pos (pow_pos (Units.ne_zero _).bot_lt _) (pow_pos (Units.ne_zero _).bot_lt _)

/-- The Haar change of variables applies to the actual rectangular measures. -/
theorem map_upperCoordinates (a : F.Carrierˣ) (m n : ℕ) :
    letI := T.topology
    ∀ [MeasurableSpace F.Carrier] [MeasurableAdd₂ F.Carrier] [MeasurableMul F.Carrier]
      [BorelSpace (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)]
      (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μ.IsAddHaarMeasure],
      μ.map (upperCoordinates a m n) = rectangularScale T a m n • μ := by
  let := T.topology
  intro _ _ _ _ μ _
  exact map_rectangularConj_padic F T μ _ _

/-- The normalized source induction weight on the Levi element obtained by
moving the full inverse diagonal through the block permutation. -/
def inductionWeight (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) : ℂ :=
  (((T.determinantNorm (m + 1) (characterChangeElement a m)⁻¹ : ℝ≥0) : ℝ) : ℂ) ^
      ((s + (n + 1 : ℕ)) / 2) *
    (((T.determinantNorm (n + 1) (raisedDiagonal a n (m + 1))⁻¹ : ℝ≥0) : ℝ) : ℂ) ^
      (-((s + (m + 1 : ℕ)) / 2))

theorem inductionWeight_ne_zero (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) :
    inductionWeight T a m n s ≠ 0 := by
  unfold inductionWeight
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ?_))
    (Complex.cpow_ne_zero_iff.mpr (.inl ?_)) <;>
    exact_mod_cast Units.ne_zero _

/-- The scalar from the Haar and induction weights of the original Jacquet
integral. Interchanging the ranks and negating `s` gives the swapped weight. -/
def jacquetWeight (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) : ℂ :=
  (rectangularScale T a n m : ℂ) * inductionWeight T a m n s

theorem jacquetWeight_ne_zero (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) :
    jacquetWeight T a m n s ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (rectangularScale_pos T a n m).ne')
    (inductionWeight_ne_zero T a m n s)

private def diagDegree (m : ℕ) : ℕ := ∑ i : Fin (m + 1), (m - i.val)

private theorem diagDegree_cast (m : ℕ) :
    (diagDegree m : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
  have h : (diagDegree m : ℂ) * 2 = (m : ℂ) * ((m : ℂ) + 1) := by
    exact_mod_cast sum_fin_sub_mul_two m
  linear_combination h / 2

private theorem determinantNorm_diagonal (a : F.Carrierˣ) (m : ℕ) :
    T.determinantNorm (m + 1) (characterChangeElement a m) =
      T.normalizedAbsUnits a ^ diagDegree m := by
  apply Units.ext
  apply NNReal.eq
  change T.shahidiAbsoluteValue (Matrix.det (characterChangeElement a m).val) = _
  rw [abv_det_characterChangeElement]
  rfl

private theorem determinantNorm_raisedDiagonal (a : F.Carrierˣ) (m r : ℕ) :
    T.determinantNorm (m + 1) (raisedDiagonal a m r) =
      T.normalizedAbsUnits a ^ (r * (m + 1) + diagDegree m) := by
  rw [raisedDiagonal, map_mul, T.determinantNorm_scalar, map_pow, ← pow_mul,
    determinantNorm_diagonal, pow_add]

private theorem jacquetWeight_exp (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) :
    jacquetWeight T a m n s =
      Complex.exp ((Real.log (T.normalizedAbs (a : F.Carrier)) : ℂ) *
        ((diagDegree m : ℂ) * ((n + 1 : ℕ) - s) / 2 +
          ((((m + 1) * (n + 1) + diagDegree n : ℕ) : ℂ)) * (s - (m + 1 : ℕ)) / 2)) := by
  let x := T.normalizedAbs (a : F.Carrier)
  have hx : 0 < x := by
    change 0 < ((T.normalizedAbsUnits a : ℝ≥0) : ℝ)
    exact_mod_cast (Units.ne_zero (T.normalizedAbsUnits a)).bot_lt
  let d := (x ^ diagDegree m)⁻¹
  let e := (x ^ ((m + 1) * (n + 1) + diagDegree n))⁻¹
  have hd : 0 < d := inv_pos.mpr (pow_pos hx _)
  have he : 0 < e := inv_pos.mpr (pow_pos hx _)
  have hQ : (rectangularScale T a n m : ℝ) = e ^ (m + 1) / d ^ (n + 1) := by
    simp only [rectangularScale, map_inv, determinantNorm_diagonal, determinantNorm_raisedDiagonal,
      NNReal.coe_div, NNReal.coe_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      NNReal.coe_inv, T.normalizedAbsUnits_coe, d, e, x]
  have hD : inductionWeight T a m n s = (d : ℂ) ^ ((s + (n + 1 : ℕ)) / 2) *
      (e : ℂ) ^ (-((s + (m + 1 : ℕ)) / 2)) := by
    simp only [inductionWeight, map_inv, determinantNorm_diagonal, determinantNorm_raisedDiagonal,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, NNReal.coe_pow, NNReal.coe_inv,
      T.normalizedAbsUnits_coe, d, e, x]
  rw [jacquetWeight, hQ, hD, ← Real.exp_log (div_pos (pow_pos he _) (pow_pos hd _)),
    Complex.ofReal_exp, ofReal_cpow_eq_exp hd, ofReal_cpow_eq_exp he, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [Real.log_div (pow_ne_zero _ he.ne') (pow_ne_zero _ hd.ne'), Real.log_pow, Real.log_pow]
  simp only [d, e, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- The quotient of the two weights contributes `|a|^((m+1)(n+1)s)`.
The remaining determinant powers cancel using the sum of the diagonal exponents. -/
theorem jacquetWeight_change (a : F.Carrierˣ) (m n : ℕ) (s : ℂ) :
    jacquetWeight T a m n s =
      spectralPoint T.residueCardinality s ^
        (((m + 1) * (n + 1) : ℕ) * T.ord (a : F.Carrier) : ℤ) *
      jacquetWeight T a n m (-s) := by
  let N := (m + 1) * (n + 1)
  have hq : (0 : ℝ) < T.residueCardinality := T.residueCardinality_real_pos
  have hqC : (T.residueCardinality : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have habs : T.normalizedAbs (a : F.Carrier) =
      (T.residueCardinality : ℝ) ^ (-T.ord (a : F.Carrier)) :=
    T.normalizedAbs_of_ne_zero (Units.ne_zero a)
  have hSp : spectralPoint T.residueCardinality s ^ (N * T.ord (a : F.Carrier) : ℤ) =
      Complex.exp ((Real.log (T.normalizedAbs (a : F.Carrier)) : ℂ) * (N : ℂ) * s) := by
    rw [spectralPoint, Complex.cpow_def_of_ne_zero hqC, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hq.le, ← Complex.exp_int_mul, habs, Real.log_zpow]
    congr 1
    push_cast
    ring
  rw [jacquetWeight_exp, jacquetWeight_exp, hSp, ← Complex.exp_add]
  congr 1
  push_cast
  rw [diagDegree_cast, diagDegree_cast]
  dsimp only [N]
  push_cast
  ring

end Langlands.Shahidi.LocalCoefficientCharacterChange

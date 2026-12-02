import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Group.GL.CartanProof
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof

/-! # The minor weight and the height on Cartan cells of `GL_n`

The weight `minorSphericalWeight` and the height `matrixHeight` are bi-invariant under the
integral matrices `Iwasawa.integralRange`, and at a diagonal matrix whose entries have absolute
values increasing along the diagonal the square of the weight is at least
`∏_{i<j} |a_i| / |a_j|`, the modulus of the upper triangular Borel subgroup.
-/

noncomputable section

open Finset

namespace Langlands.BaseChange

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

section Integral

/-- Integral elements have absolute value at most one. -/
theorem residueNormalizedAbsoluteValue_le_one_of_mem_integer {x : F}
    (hx : x ∈ (ValuativeRel.valuation F).integer) :
    LocalField.residueNormalizedAbsoluteValue F x ≤ 1 := by
  have hv : x ≤ᵥ 1 :=
    (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) x 1).mpr
      (by simpa using (Valuation.mem_integer_iff _ x).mp hx)
  simpa using LocalField.residueNormalizedAbsoluteValue_le_of_vle F hv

/-- A determinant of a matrix with entries of absolute value at most one has absolute value at
most one. -/
theorem abs_det_le_one {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (hA : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ 1) :
    LocalField.residueNormalizedAbsoluteValue F A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine residueNormalizedAbsoluteValue_sum_le _ _ zero_le_one fun σ _ => ?_
  have hprod : LocalField.residueNormalizedAbsoluteValue F (∏ i, A (σ i) i) ≤ 1 := by
    rw [AbsoluteValue.map_prod]
    exact Finset.prod_le_one₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact hprod
  · rw [h, Units.neg_smul, one_smul, AbsoluteValue.map_neg]
    exact hprod

theorem minorNorm_le_one {d : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ 1) :
    minorNorm F n d A ≤ 1 :=
  minorNorm_le zero_le_one fun _ _ => abs_det_le_one fun _ _ => hA _ _

variable (F) in
/-- The integral invertible matrices, for the valuation of `F`. -/
abbrev integralGL (n : ℕ) : Subgroup (GeneralLinear n F) :=
  Langlands.GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n

theorem abs_entry_le_one {k : GeneralLinear n F} (hk : k ∈ integralGL F n) (i j : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F ((k : Matrix (Fin n) (Fin n) F) i j) ≤ 1 :=
  residueNormalizedAbsoluteValue_le_one_of_mem_integer (GeneralLinear.Cartan.entry_mem_of_mem hk i j)

theorem abs_det_integralGL {k : GeneralLinear n F} (hk : k ∈ integralGL F n) :
    LocalField.residueNormalizedAbsoluteValue F (k : Matrix (Fin n) (Fin n) F).det = 1 := by
  have h1 := abs_det_le_one (abs_entry_le_one hk)
  have h2 := abs_det_le_one (abs_entry_le_one ((integralGL F n).inv_mem hk))
  have hmul : LocalField.residueNormalizedAbsoluteValue F (k : Matrix (Fin n) (Fin n) F).det *
      LocalField.residueNormalizedAbsoluteValue F
        ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det = 1 := by
    rw [← AbsoluteValue.map_mul, ← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.det_one, AbsoluteValue.map_one]
  have h0 := AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
    (k : Matrix (Fin n) (Fin n) F).det
  have h0' := AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
    ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det
  nlinarith

theorem minorNorm_integral_mul {d : ℕ} {k : GeneralLinear n F} (hk : k ∈ integralGL F n)
    (A : Matrix (Fin n) (Fin n) F) :
    minorNorm F n d ((k : Matrix (Fin n) (Fin n) F) * A) = minorNorm F n d A := by
  refine le_antisymm ?_ ?_
  · calc minorNorm F n d ((k : Matrix (Fin n) (Fin n) F) * A)
        ≤ minorNorm F n d (k : Matrix (Fin n) (Fin n) F) * minorNorm F n d A :=
          minorNorm_mul_le d _ _
      _ ≤ 1 * minorNorm F n d A :=
          mul_le_mul_of_nonneg_right (minorNorm_le_one (abs_entry_le_one hk))
            (minorNorm_nonneg d A)
      _ = minorNorm F n d A := one_mul _
  · have hA : A = ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
        ((k : Matrix (Fin n) (Fin n) F) * A) := by
      rw [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, one_mul]
    calc minorNorm F n d A = minorNorm F n d (((k⁻¹ : GeneralLinear n F) :
          Matrix (Fin n) (Fin n) F) * ((k : Matrix (Fin n) (Fin n) F) * A)) := by rw [← hA]
      _ ≤ minorNorm F n d ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
            minorNorm F n d ((k : Matrix (Fin n) (Fin n) F) * A) := minorNorm_mul_le d _ _
      _ ≤ 1 * minorNorm F n d ((k : Matrix (Fin n) (Fin n) F) * A) :=
          mul_le_mul_of_nonneg_right
            (minorNorm_le_one (abs_entry_le_one ((integralGL F n).inv_mem hk)))
            (minorNorm_nonneg d _)
      _ = _ := one_mul _

theorem minorNorm_mul_integral {d : ℕ} {k : GeneralLinear n F} (hk : k ∈ integralGL F n)
    (A : Matrix (Fin n) (Fin n) F) :
    minorNorm F n d (A * (k : Matrix (Fin n) (Fin n) F)) = minorNorm F n d A := by
  refine le_antisymm ?_ ?_
  · calc minorNorm F n d (A * (k : Matrix (Fin n) (Fin n) F))
        ≤ minorNorm F n d A * minorNorm F n d (k : Matrix (Fin n) (Fin n) F) :=
          minorNorm_mul_le d _ _
      _ ≤ minorNorm F n d A * 1 :=
          mul_le_mul_of_nonneg_left (minorNorm_le_one (abs_entry_le_one hk))
            (minorNorm_nonneg d A)
      _ = minorNorm F n d A := mul_one _
  · have hA : A = (A * (k : Matrix (Fin n) (Fin n) F)) *
        ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
      rw [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, mul_one]
    calc minorNorm F n d A = minorNorm F n d ((A * (k : Matrix (Fin n) (Fin n) F)) *
          ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) := by rw [← hA]
      _ ≤ minorNorm F n d (A * (k : Matrix (Fin n) (Fin n) F)) *
            minorNorm F n d ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
          minorNorm_mul_le d _ _
      _ ≤ minorNorm F n d (A * (k : Matrix (Fin n) (Fin n) F)) * 1 :=
          mul_le_mul_of_nonneg_left
            (minorNorm_le_one (abs_entry_le_one ((integralGL F n).inv_mem hk)))
            (minorNorm_nonneg d _)
      _ = _ := mul_one _

theorem entryNorm_integral_mul {k : GeneralLinear n F} (hk : k ∈ integralGL F n)
    (A : Matrix (Fin n) (Fin n) F) :
    entryNorm F n ((k : Matrix (Fin n) (Fin n) F) * A) = entryNorm F n A := by
  have hle : ∀ (k : GeneralLinear n F), k ∈ integralGL F n → ∀ B : Matrix (Fin n) (Fin n) F,
      entryNorm F n ((k : Matrix (Fin n) (Fin n) F) * B) ≤ entryNorm F n B := by
    intro k hk B
    refine entryNorm_le (entryNorm_nonneg B) fun i j => ?_
    rw [Matrix.mul_apply]
    refine residueNormalizedAbsoluteValue_sum_le _ _ (entryNorm_nonneg B) fun l _ => ?_
    rw [AbsoluteValue.map_mul]
    calc _ ≤ 1 * entryNorm F n B :=
          mul_le_mul (abs_entry_le_one hk i l) (le_entryNorm B l j) (AbsoluteValue.nonneg _ _)
            zero_le_one
      _ = _ := one_mul _
  refine le_antisymm (hle k hk A) ?_
  have hA : A = ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
      ((k : Matrix (Fin n) (Fin n) F) * A) := by
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, one_mul]
  conv_lhs => rw [hA]
  exact hle _ ((integralGL F n).inv_mem hk) _

theorem entryNorm_mul_integral {k : GeneralLinear n F} (hk : k ∈ integralGL F n)
    (A : Matrix (Fin n) (Fin n) F) :
    entryNorm F n (A * (k : Matrix (Fin n) (Fin n) F)) = entryNorm F n A := by
  have hle : ∀ (k : GeneralLinear n F), k ∈ integralGL F n → ∀ B : Matrix (Fin n) (Fin n) F,
      entryNorm F n (B * (k : Matrix (Fin n) (Fin n) F)) ≤ entryNorm F n B := by
    intro k hk B
    refine entryNorm_le (entryNorm_nonneg B) fun i j => ?_
    rw [Matrix.mul_apply]
    refine residueNormalizedAbsoluteValue_sum_le _ _ (entryNorm_nonneg B) fun l _ => ?_
    rw [AbsoluteValue.map_mul]
    calc _ ≤ entryNorm F n B * 1 :=
          mul_le_mul (le_entryNorm B i l) (abs_entry_le_one hk l j) (AbsoluteValue.nonneg _ _)
            (entryNorm_nonneg B)
      _ = _ := mul_one _
  refine le_antisymm (hle k hk A) ?_
  have hA : A = (A * (k : Matrix (Fin n) (Fin n) F)) *
      ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
    rw [mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, mul_one]
  conv_lhs => rw [hA]
  exact hle _ ((integralGL F n).inv_mem hk) _

/-- The minor weight is bi-invariant under the integral matrices. -/
theorem minorSphericalWeight_integral_mul_mul {k₁ k₂ : GeneralLinear n F}
    (hk₁ : k₁ ∈ integralGL F n) (hk₂ : k₂ ∈ integralGL F n) (y : GeneralLinear n F) :
    minorSphericalWeight F n (k₁ * y * k₂) = minorSphericalWeight F n y := by
  unfold minorSphericalWeight
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
    Matrix.det_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul, abs_det_integralGL hk₁,
    abs_det_integralGL hk₂, one_mul, mul_one, minorNorm_mul_integral hk₂,
    minorNorm_integral_mul hk₁]

/-- The height is bi-invariant under the integral matrices. -/
theorem matrixHeight_integral_mul_mul {k₁ k₂ : GeneralLinear n F}
    (hk₁ : k₁ ∈ integralGL F n) (hk₂ : k₂ ∈ integralGL F n) (y : GeneralLinear n F) :
    matrixHeight F n (k₁ * y * k₂) = matrixHeight F n y := by
  unfold matrixHeight
  have h1 : entryNorm F n ((k₁ * y * k₂ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      entryNorm F n (y : Matrix (Fin n) (Fin n) F) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      entryNorm_mul_integral hk₂, entryNorm_integral_mul hk₁]
  have h2 : entryNorm F n (((k₁ * y * k₂)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
    rw [mul_inv_rev, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, ← mul_assoc,
      entryNorm_mul_integral ((integralGL F n).inv_mem hk₁),
      entryNorm_integral_mul ((integralGL F n).inv_mem hk₂)]
  rw [h1, h2]

end Integral

section Diagonal

/-- For a function increasing along `Fin n`, the product over any `d`-element subset is at most
the product over the last `d` indices. -/
theorem prod_le_prod_top {f : Fin n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Monotone f) {d : ℕ}
    (s : Finset (Fin n)) (hs : s.card = d) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val), f i := by
  classical
  set T := univ.filter (fun i : Fin n => n - d ≤ i.val)
  have hdn : d ≤ n := by
    have := s.card_le_univ
    simpa [hs] using this
  have hT : T.card = d := by
    have hT' : T = (univ.filter (fun i : Fin n => n - d ≤ i.val)) := rfl
    rw [hT']
    have : (univ.filter (fun i : Fin n => n - d ≤ i.val)).card =
        (Finset.Ico (n - d) n).card := by
      rw [← Finset.card_map Fin.valEmbedding]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, i.isLt⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x, h2⟩, h1, rfl⟩
    rw [this, Nat.card_Ico]
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Finset.card_eq_zero.mp hs, Finset.card_eq_zero.mp hT]
  · let i₀ : Fin n := ⟨n - d, by omega⟩
    have hcard : (s \ T).card = (T \ s).card := by
      have h1 := Finset.card_sdiff_add_card_inter s T
      have h2 := Finset.card_sdiff_add_card_inter T s
      rw [Finset.inter_comm] at h2
      omega
    have hsT : ∀ i ∈ s \ T, f i ≤ f i₀ := by
      intro i hi
      have : ¬ (n - d ≤ i.val) := by simpa [T] using (Finset.mem_sdiff.mp hi).2
      exact hf (Fin.le_iff_val_le_val.mpr (by simp only [i₀]; omega))
    have hTs : ∀ i ∈ T \ s, f i₀ ≤ f i := by
      intro i hi
      have : n - d ≤ i.val := by simpa [T] using (Finset.mem_sdiff.mp hi).1
      exact hf (Fin.le_iff_val_le_val.mpr (by simp only [i₀]; omega))
    rw [← Finset.prod_inter_mul_prod_sdiff s T, ← Finset.prod_inter_mul_prod_sdiff T s,
      Finset.inter_comm T s]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hf0 i)
    calc ∏ i ∈ s \ T, f i ≤ ∏ _i ∈ s \ T, f i₀ :=
          Finset.prod_le_prod₀ (fun i _ => hf0 i) hsT
      _ = f i₀ ^ (s \ T).card := Finset.prod_const _
      _ = f i₀ ^ (T \ s).card := by rw [hcard]
      _ = ∏ _i ∈ T \ s, f i₀ := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ T \ s, f i := Finset.prod_le_prod₀ (fun _ _ => hf0 i₀) hTs

/-- Each index `i` lies in exactly `i` of the sets of the last `d` indices, `0 < d < n`. -/
theorem card_filter_top_le (i : Fin n) :
    ((Finset.Ioo 0 n).filter (fun d => n - d ≤ i.val)).card = i.val := by
  have h : (Finset.Ioo 0 n).filter (fun d => n - d ≤ i.val) = Finset.Ico (n - i.val) n := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    have := i.isLt
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩
  rw [h, Nat.card_Ico]
  have := i.isLt
  omega

theorem sum_top_eq (ℓ : Fin n → ℝ) :
    ∑ d ∈ Finset.Ioo 0 n, ∑ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val), ℓ i =
      ∑ i : Fin n, (i.val : ℝ) * ℓ i := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun i => (Finset.Ioo 0 n).filter
    (fun d => n - d ≤ i.val))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, card_filter_top_le, nsmul_eq_mul]
  · intro d i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]

theorem sum_Ioi_left (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, ℓ i = ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * ℓ i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]

theorem sum_Ioi_right (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ℓ j = ∑ j : Fin n, (j.val : ℝ) * ℓ j := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => Finset.Iio j)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  · intro i j
    simp only [Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio, and_true]

theorem sum_Ioo_natCast_of_pos (hn : 0 < n) :
    ∑ d ∈ Finset.Ioo 0 n, (d : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h1 : ∑ d ∈ Finset.range n, (d : ℝ) = ∑ d ∈ Finset.Ioo 0 n, (d : ℝ) := by
    have hr : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have h2 : (∑ d ∈ Finset.range n, (d : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have := Finset.sum_range_id_mul_two n
    have hc : ((∑ d ∈ Finset.range n, d : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sum] at hc
    rw [hc, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← h1]
  linarith

/-- The exponent identity behind `δ₀^{1/2}`: for `ℓ : Fin n → ℝ`,
`2 ∑_{0<d<n} ((d/n) ∑_i ℓ_i - ∑_{i ≥ n-d} ℓ_i) = ∑_{i<j} (ℓ_i - ℓ_j)`. -/
theorem two_mul_sum_top_eq (hn : 0 < n) (ℓ : Fin n → ℝ) :
    2 * ∑ d ∈ Finset.Ioo 0 n, ((d : ℝ) / n * ∑ i, ℓ i -
        ∑ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val), ℓ i) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (ℓ i - ℓ j) := by
  simp only [Finset.sum_sub_distrib]
  rw [sum_top_eq, sum_Ioi_left, sum_Ioi_right, ← Finset.sum_mul, ← Finset.sum_div,
    sum_Ioo_natCast_of_pos hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : ∀ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - i.val := by
    intro i
    have := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  simp only [hcast]
  rw [Finset.mul_sum]
  have : ∀ i : Fin n, ((n : ℝ) * ((n : ℝ) - 1) / 2 / n) * ℓ i = ((n : ℝ) - 1) / 2 * ℓ i := by
    intro i
    field_simp
  simp only [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The largest `d × d` minor of a diagonal matrix whose entries increase in absolute value is at
most the product of the last `d` entries. -/
theorem minorNorm_diagonal_le {a : Fin n → F}
    (hmono : Monotone fun i => LocalField.residueNormalizedAbsoluteValue F (a i)) (d : ℕ) :
    minorNorm F n d (Matrix.diagonal a) ≤
      ∏ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val),
        LocalField.residueNormalizedAbsoluteValue F (a i) := by
  have h0 : 0 ≤ ∏ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val),
      LocalField.residueNormalizedAbsoluteValue F (a i) :=
    Finset.prod_nonneg fun i _ => AbsoluteValue.nonneg _ _
  refine minorNorm_le h0 fun s t => ?_
  rw [Archimedean.CompoundMinorProduct.minor_diagonal]
  split_ifs with hst
  · rw [AbsoluteValue.map_prod]
    exact prod_le_prod_top (fun i => AbsoluteValue.nonneg _ _) hmono s.1 s.2
  · rw [AbsoluteValue.map_zero]
    exact h0

/-- At a diagonal matrix of units whose absolute values increase along the diagonal, the square
of the minor weight is at least `∏_{i<j} |a_i| / |a_j|`. -/
theorem prod_div_le_minorSphericalWeight_sq (hn : 0 < n) (a : Fin n → Fˣ)
    (hmono : Monotone fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        LocalField.residueNormalizedAbsoluteValue F (a i : F) /
          LocalField.residueNormalizedAbsoluteValue F (a j : F) ≤
      minorSphericalWeight F n (Langlands.GeneralLinear.Iwasawa.diagonalUnits a) ^ 2 := by
  set f : Fin n → ℝ := fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)
  have hf : ∀ i, 0 < f i := fun i => AbsoluteValue.pos _ (a i).ne_zero
  set ℓ : Fin n → ℝ := fun i => Real.log (f i)
  have hdet : LocalField.residueNormalizedAbsoluteValue F
      ((Langlands.GeneralLinear.Iwasawa.diagonalUnits a : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det =
      ∏ i, f i := by
    change LocalField.residueNormalizedAbsoluteValue F (Matrix.diagonal fun i => (a i : F)).det = _
    rw [Matrix.det_diagonal, AbsoluteValue.map_prod]
  set P : ℕ → ℝ := fun d => ∏ i ∈ univ.filter (fun i : Fin n => n - d ≤ i.val), f i
  have hP : ∀ d, 0 < P d := fun d => Finset.prod_pos fun i _ => hf i
  set Y : ℝ := ∏ d ∈ Finset.Ioo 0 n, (∏ i, f i) ^ ((d : ℝ) / n) / P d
  have hY : 0 < Y := Finset.prod_pos fun d _ =>
    div_pos (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hf i) _) (hP d)
  have hYX : Y ≤ minorSphericalWeight F n (Langlands.GeneralLinear.Iwasawa.diagonalUnits a) := by
    unfold minorSphericalWeight
    rw [hdet]
    refine Finset.prod_le_prod₀ (fun d _ => (div_pos (Real.rpow_pos_of_pos
      (Finset.prod_pos fun i _ => hf i) _) (hP d)).le) fun d hd => ?_
    have hm := minorNorm_pos (Finset.mem_Ioo.mp hd).2.le (Langlands.GeneralLinear.Iwasawa.diagonalUnits a)
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ => (hf i).le) _) hm ?_
    exact minorNorm_diagonal_le (a := fun i => (a i : F)) hmono d
  have hlogY : Real.log (Y ^ 2) = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (ℓ i - ℓ j) := by
    rw [← two_mul_sum_top_eq hn ℓ, Real.log_pow, Real.log_prod (fun d hd => (div_pos
      (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hf i) _) (hP d)).ne')]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Real.log_div (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hf i) _).ne' (hP d).ne',
      Real.log_rpow (Finset.prod_pos fun i _ => hf i),
      Real.log_prod (fun i _ => (hf i).ne'), Real.log_prod (fun i _ => (hf i).ne')]
  have hlogR : Real.log (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i / f j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (ℓ i - ℓ j) := by
    rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => div_pos (hf i) (hf j)).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (fun j _ => (div_pos (hf i) (hf j)).ne')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_div (hf i).ne' (hf j).ne']
  have hR : 0 < ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i / f j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => div_pos (hf i) (hf j)
  have heq : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i / f j = Y ^ 2 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hR) (Set.mem_Ioi.mpr (pow_pos hY 2))
      (hlogR.trans hlogY.symm)
  change ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i / f j ≤ _
  rw [heq]
  exact pow_le_pow_left₀ hY.le hYX 2

end Diagonal

end Langlands.BaseChange

import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.EllipticConjugationCompactness

/-! # Heights of elements conjugating into a compact set of elliptic elements of `GL_n` -/

noncomputable section

open Matrix

namespace Langlands.BaseChange

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The entry norm is submultiplicative on powers. -/
theorem entryNorm_pow_le (hn : 0 < n) (A : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    entryNorm F n (A ^ k) ≤ entryNorm F n A ^ k := by
  induction k with
  | zero => simp [entryNorm_one hn]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (entryNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (entryNorm_nonneg A))

/-- The ultrametric bound for a matrix applied to a vector. -/
theorem residueNormalizedAbsoluteValue_mulVec_apply_le (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : entryNorm F n A ≤ a)
    (hv : ∀ j, LocalField.residueNormalizedAbsoluteValue F (v j) ≤ b) (i : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F ((A *ᵥ v) i) ≤ a * b := by
  rw [Matrix.mulVec, dotProduct]
  refine residueNormalizedAbsoluteValue_sum_le _ _ (mul_nonneg ha hb) fun j _ => ?_
  rw [AbsoluteValue.map_mul]
  exact mul_le_mul ((le_entryNorm A i j).trans hA) (hv j) (AbsoluteValue.nonneg _ _) ha

/-- On a compact set of pairs `(A, v)` whose cyclic basis matrix is invertible, the entries of
the inverse cyclic basis matrix are uniformly bounded. -/
private theorem exists_entryNorm_cyclicBasisMatrix_inv_le
    {S : Set (Matrix (Fin n) (Fin n) F × (Fin n → F))} (hS : IsCompact S)
    (hdet : ∀ p ∈ S, (cyclicBasisMatrix p.1 p.2).det ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ S, entryNorm F n (cyclicBasisMatrix p.1 p.2)⁻¹ ≤ B := by
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  have hK := continuous_cyclicBasisMatrix F n
  let Φ : Matrix (Fin n) (Fin n) F × (Fin n → F) → Fin n → Fin n → ℝ := fun p i j =>
    LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2 i j)
  have hΦ : Continuous Φ := continuous_pi fun i => continuous_pi fun j =>
    hc.comp ((continuous_apply j).comp ((continuous_apply i).comp hK))
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn hΦ.continuousOn
  have hentry : ∀ p ∈ S, ∀ i j,
      LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2 i j) ≤ max C₁ 1 := by
    intro p hp i j
    have h1 : ‖Φ p i j‖ ≤ ‖Φ p‖ := (norm_le_pi_norm (Φ p i) j).trans (norm_le_pi_norm (Φ p) i)
    rw [Real.norm_eq_abs, abs_of_nonneg (AbsoluteValue.nonneg _ _)] at h1
    exact (h1.trans (hC₁ p hp)).trans (le_max_left _ _)
  rcases S.eq_empty_or_nonempty with hSe | hne
  · exact ⟨1, le_rfl, fun p hp => by simp [hSe] at hp⟩
  have hdc : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) F × (Fin n → F) =>
        LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2).det) S :=
    (hc.comp hK.matrix_det).continuousOn
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hdc
  set δ := LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p₀.1 p₀.2).det
  have hδ : 0 < δ := AbsoluteValue.pos _ (hdet p₀ hp₀)
  refine ⟨max 1 (δ⁻¹ * max C₁ 1 ^ n), le_max_left _ _, fun p hp => ?_⟩
  refine entryNorm_le (zero_le_one.trans (le_max_left _ _)) fun i j => ?_
  refine ((residueNormalizedAbsoluteValue_inv_apply_le _ (le_max_right C₁ 1)
    (hentry p hp) i j).trans ?_).trans (le_max_right _ _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
  exact inv_anti₀ hδ (hmin hp)

/-- **Height of a conjugating element.** Let `C` be a compact set of elements of `GL_n(F)` with
irreducible characteristic polynomials. There is a constant `B ≥ 1` such that for every `g` and
every `x ∈ C`, with `y = g x g⁻¹` and `M = max (‖y‖, ‖y⁻¹‖)` (largest absolute values of
entries), `‖g‖ ‖g⁻¹‖ ≤ B M^(n - 1)`. -/
theorem exists_entryNorm_mul_entryNorm_inv_le_conj (hn : 0 < n)
    {C : Set (GeneralLinear n F)} (hC : IsCompact C)
    (hCe : ∀ x ∈ C, Irreducible (x : Matrix (Fin n) (Fin n) F).charpoly) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g x : GeneralLinear n F, x ∈ C →
      entryNorm F n (g : Matrix (Fin n) (Fin n) F) *
          entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤
        B * max (entryNorm F n ((g * x * g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
          (entryNorm F n (((g * x * g⁻¹)⁻¹ : GeneralLinear n F) :
            Matrix (Fin n) (Fin n) F)) ^ (n - 1) := by
  classical
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  let Sv : Set (Fin n → F) := {w | ∀ j, LocalField.residueNormalizedAbsoluteValue F (w j) ≤ 1} ∩
    ⋃ i, {w | LocalField.residueNormalizedAbsoluteValue F (w i) = 1}
  have hSv : IsCompact Sv := by
    refine (isCompact_univ_pi fun _ =>
      LocalField.isCompact_residueNormalizedAbsoluteValue_le F 1).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ (isClosed_iUnion_of_finite fun i =>
        isClosed_eq (hc.comp (continuous_apply i)) continuous_const)
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (hc.comp (continuous_apply j)) continuous_const
    · intro w hw
      exact Set.mem_univ_pi.mpr fun j => hw.1 j
  have hSv0 : ∀ w ∈ Sv, w ≠ 0 := by
    rintro w ⟨-, hw⟩ rfl
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    simp at hi
  let S : Set (Matrix (Fin n) (Fin n) F × (Fin n → F)) :=
    (fun p : GeneralLinear n F × (Fin n → F) => ((p.1 : Matrix (Fin n) (Fin n) F), p.2)) ''
      (C ×ˢ Sv)
  have hS : IsCompact S := (hC.prod hSv).image
    ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have hSdet : ∀ p ∈ S, (cyclicBasisMatrix p.1 p.2).det ≠ 0 := by
    rintro _ ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_cyclicBasisMatrix_of_irreducible (hCe x hx) (hSv0 w hw))).ne_zero
  obtain ⟨B, hB, hbound⟩ := exists_entryNorm_cyclicBasisMatrix_inv_le hS hSdet
  refine ⟨B, hB, fun g x hx => ?_⟩
  set y : GeneralLinear n F := g * x * g⁻¹ with hy
  set M := max (entryNorm F n (y : Matrix (Fin n) (Fin n) F))
    (entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) with hM_def
  have hM : 1 ≤ M := one_le_max_entryNorm hn y
  set gi : Matrix (Fin n) (Fin n) F := ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  obtain ⟨⟨i₀, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => LocalField.residueNormalizedAbsoluteValue F (gi p.1 p.2))
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  set c : F := gi i₀ j
  have hN₂ : entryNorm F n gi = LocalField.residueNormalizedAbsoluteValue F c :=
    le_antisymm (entryNorm_le (AbsoluteValue.nonneg _ _) fun a b => hmax (a, b)
      (Finset.mem_univ _)) (le_entryNorm _ i₀ j)
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 := entryNorm_mul_le (g : Matrix (Fin n) (Fin n) F) gi
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
      entryNorm_one hn, hN₂, h0, map_zero, mul_zero] at h1
    exact absurd h1 (by norm_num)
  have hcpos : 0 < LocalField.residueNormalizedAbsoluteValue F c := AbsoluteValue.pos _ hc0
  set v : Fin n → F := c⁻¹ • (gi *ᵥ Pi.single j 1)
  have hv : ∀ i, v i = c⁻¹ * gi i j := by
    intro i
    simp [v]
  have hvS : v ∈ Sv := by
    refine ⟨fun i => ?_, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
    · rw [hv, AbsoluteValue.map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hmax (i, j) (Finset.mem_univ _)) hcpos.le
    · change LocalField.residueNormalizedAbsoluteValue F (v i₀) = 1
      rw [hv, inv_mul_cancel₀ hc0, map_one]
  have hpS : ((x : Matrix (Fin n) (Fin n) F), v) ∈ S := ⟨(x, v), ⟨hx, hvS⟩, rfl⟩
  have hw : (g : Matrix (Fin n) (Fin n) F) *ᵥ v = c⁻¹ • Pi.single j 1 := by
    simp only [v, gi, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
      Matrix.one_mulVec]
  have hunit := isUnit_cyclicBasisMatrix_of_irreducible (hCe x hx) (hSv0 v hvS)
  have hg : (g : Matrix (Fin n) (Fin n) F) =
      cyclicBasisMatrix (y : Matrix (Fin n) (Fin n) F) ((g : Matrix (Fin n) (Fin n) F) *ᵥ v) *
        (cyclicBasisMatrix (x : Matrix (Fin n) (Fin n) F) v)⁻¹ := by
    rw [hy, cyclicBasisMatrix_conj, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.mul_one]
  have hBy : entryNorm F n (cyclicBasisMatrix (y : Matrix (Fin n) (Fin n) F)
      ((g : Matrix (Fin n) (Fin n) F) *ᵥ v)) ≤
        M ^ (n - 1) * (LocalField.residueNormalizedAbsoluteValue F c)⁻¹ := by
    have hpos : 0 ≤ M ^ (n - 1) * (LocalField.residueNormalizedAbsoluteValue F c)⁻¹ :=
      mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (inv_nonneg.mpr hcpos.le)
    refine entryNorm_le hpos fun i k => ?_
    rw [cyclicBasisMatrix, Matrix.of_apply]
    refine residueNormalizedAbsoluteValue_mulVec_apply_le _ _
      (pow_nonneg (zero_le_one.trans hM) _) (inv_nonneg.mpr hcpos.le) ?_ ?_ i
    · refine (entryNorm_pow_le hn _ _).trans ((pow_le_pow_left₀ (entryNorm_nonneg _)
        (le_max_left _ _) _).trans (pow_le_pow_right₀ hM ?_))
      have := k.isLt
      omega
    · intro l
      rw [hw, Pi.smul_apply, smul_eq_mul]
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl, hcpos.le]
  have hb2 : entryNorm F n (cyclicBasisMatrix (x : Matrix (Fin n) (Fin n) F) v)⁻¹ ≤ B :=
    hbound ((x : Matrix (Fin n) (Fin n) F), v) hpS
  have hgle : entryNorm F n (g : Matrix (Fin n) (Fin n) F) ≤
      M ^ (n - 1) * (LocalField.residueNormalizedAbsoluteValue F c)⁻¹ * B := by
    rw [hg]
    exact (entryNorm_mul_le _ _).trans (mul_le_mul hBy hb2 (entryNorm_nonneg _)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (inv_nonneg.mpr hcpos.le)))
  calc entryNorm F n (g : Matrix (Fin n) (Fin n) F) * entryNorm F n gi
      ≤ (M ^ (n - 1) * (LocalField.residueNormalizedAbsoluteValue F c)⁻¹ * B) *
          LocalField.residueNormalizedAbsoluteValue F c := by
        rw [hN₂]
        exact mul_le_mul_of_nonneg_right hgle hcpos.le
    _ = B * M ^ (n - 1) := by
        field_simp

/-- In the determinant window `0 ≤ ord(det g) < n`, the larger of `‖g‖` and `‖g⁻¹‖` is at most
`q ‖g‖ ‖g⁻¹‖`, where `q` is the residue cardinality. -/
theorem max_entryNorm_le_mul_of_mem_degreeWindow (hn : 0 < n) {g : GeneralLinear n F}
    (hg : g ∈ degreeWindow (determinantOrder F n) n 0) :
    max (entryNorm F n (g : Matrix (Fin n) (Fin n) F))
        (entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) ≤
      (LocalField.residueCardinality F : ℝ) * (entryNorm F n (g : Matrix (Fin n) (Fin n) F) *
        entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) := by
  set q : ℝ := (LocalField.residueCardinality F : ℝ)
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (LocalField.residueCardinality_gt_one F).le
  set N₁ := entryNorm F n (g : Matrix (Fin n) (Fin n) F)
  set N₂ := entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  set k : ℤ := (determinantOrder F n g).toAdd with hk
  obtain ⟨hk0, hkn⟩ := hg
  rw [← hk] at hk0 hkn
  rw [zero_add] at hkn
  have hdet : LocalField.residueNormalizedAbsoluteValue F (g : Matrix (Fin n) (Fin n) F).det =
      q ^ (-k) := by
    have h := Plancherel.fieldNormUnits_zpow F (GeneralLinear.determinant g)
    rw [Plancherel.fieldNormUnits_val] at h
    exact h
  have hdet' : LocalField.residueNormalizedAbsoluteValue F
      ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det = q ^ k := by
    have h1 : ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det *
        (g : Matrix (Fin n) (Fin n) F).det = 1 := by
      rw [← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]
    have h2 := congrArg (LocalField.residueNormalizedAbsoluteValue F) h1
    rw [AbsoluteValue.map_mul, map_one, hdet] at h2
    have hqk : q ^ (-k) ≠ 0 := zpow_ne_zero _ (by linarith)
    rw [_root_.zpow_neg] at h2 hqk
    field_simp at h2
    exact h2
  have hN₁ : q⁻¹ ≤ N₁ := by
    have h1 : q ^ (-k) ≤ N₁ ^ n := hdet ▸ residueNormalizedAbsoluteValue_det_le_pow _
      (entryNorm_nonneg _) (le_entryNorm _)
    have h2 : q⁻¹ ^ n ≤ q ^ (-k) := by
      rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
      exact zpow_le_zpow_right₀ hq (by omega)
    exact (pow_le_pow_iff_left₀ (inv_nonneg.mpr (zero_le_one.trans hq)) (entryNorm_nonneg _)
      hn.ne').mp (h2.trans h1)
  have hN₂ : 1 ≤ N₂ := by
    have h1 : q ^ k ≤ N₂ ^ n := hdet' ▸ residueNormalizedAbsoluteValue_det_le_pow _
      (entryNorm_nonneg _) (le_entryNorm _)
    have h2 : (1 : ℝ) ^ n ≤ q ^ k := by
      rw [one_pow]
      exact one_le_zpow₀ hq hk0
    exact (pow_le_pow_iff_left₀ zero_le_one (entryNorm_nonneg _) hn.ne').mp (h2.trans h1)
  have hqN₁ : 1 ≤ q * N₁ := by
    have := mul_le_mul_of_nonneg_left hN₁ (zero_le_one.trans hq)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  have hN₁0 : 0 ≤ N₁ := entryNorm_nonneg _
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- **Height of a conjugating element in the determinant window.** Let `C` be a compact set of
elements of `GL_n(F)` with irreducible characteristic polynomials. There is `A ≥ 0` with
`σ(g) ≤ (n - 1) σ(g x g⁻¹) + A` for all `g` with `0 ≤ ord(det g) < n` and all `x ∈ C`, where
`σ = matrixHeight F n`. -/
theorem exists_matrixHeight_le_conj (hn : 0 < n) {C : Set (GeneralLinear n F)}
    (hC : IsCompact C)
    (hCe : ∀ x ∈ C, Irreducible (x : Matrix (Fin n) (Fin n) F).charpoly) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g x : GeneralLinear n F,
      g ∈ degreeWindow (determinantOrder F n) n 0 → x ∈ C →
        matrixHeight F n g ≤ ((n : ℝ) - 1) * matrixHeight F n (g * x * g⁻¹) + A := by
  obtain ⟨B, hB, hbound⟩ := exists_entryNorm_mul_entryNorm_inv_le_conj hn hC hCe
  set q : ℝ := (LocalField.residueCardinality F : ℝ)
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (LocalField.residueCardinality_gt_one F).le
  refine ⟨Real.log (q * B), Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq hB),
    fun g x hg hx => ?_⟩
  set M := max (entryNorm F n ((g * x * g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    (entryNorm F n (((g * x * g⁻¹)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
  have hM : 1 ≤ M := one_le_max_entryNorm hn _
  have hg1 := one_le_max_entryNorm hn g
  have hmax := max_entryNorm_le_mul_of_mem_degreeWindow hn hg
  have hprod := hbound g x hx
  have hle : max (entryNorm F n (g : Matrix (Fin n) (Fin n) F))
      (entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) ≤
      q * B * M ^ (n - 1) := by
    rw [mul_assoc]
    exact hmax.trans (mul_le_mul_of_nonneg_left hprod (zero_le_one.trans hq))
  calc matrixHeight F n g ≤ Real.log (q * B * M ^ (n - 1)) :=
        Real.log_le_log (zero_lt_one.trans_le hg1) hle
    _ = ((n : ℝ) - 1) * matrixHeight F n (g * x * g⁻¹) + Real.log (q * B) := by
        rw [Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)), Real.log_pow,
          Nat.cast_pred hn, matrixHeight]
        ring

/-- The same comparison for `1 + σ`: there is `D ≥ 1` with `1 + σ(g) ≤ D (1 + σ(g x g⁻¹))` for
all `g` in the determinant window and all `x ∈ C`. -/
theorem exists_one_add_matrixHeight_le_conj (hn : 0 < n) {C : Set (GeneralLinear n F)}
    (hC : IsCompact C)
    (hCe : ∀ x ∈ C, Irreducible (x : Matrix (Fin n) (Fin n) F).charpoly) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ g x : GeneralLinear n F,
      g ∈ degreeWindow (determinantOrder F n) n 0 → x ∈ C →
        1 + matrixHeight F n g ≤ D * (1 + matrixHeight F n (g * x * g⁻¹)) := by
  obtain ⟨A, hA, h⟩ := exists_matrixHeight_le_conj hn hC hCe
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n + A, by linarith, fun g x hg hx => ?_⟩
  have h1 := h g x hg hx
  have h2 := matrixHeight_nonneg (F := F) (g * x * g⁻¹)
  nlinarith

end Langlands.BaseChange

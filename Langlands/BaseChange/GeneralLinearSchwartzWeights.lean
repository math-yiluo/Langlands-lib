import Langlands.Group.GL.Basic
import Langlands.LocalField.ResidueNormalization
import Langlands.Representation.Archimedean.CompoundMinorProduct
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Translations

/-! # Minor weights and the height on `GL_n` over a nonarchimedean local field

For a square matrix `A` over a nonarchimedean local field, `entryNorm A` is the largest
absolute value of an entry and `minorNorm d A` the largest absolute value of a `d × d` minor,
for the residue-normalized absolute value. On `GL_n(F)`,

* `minorSphericalWeight y = ∏_{0 < d < n} |det y|^{d/n} / minorNorm d y`, which is
  `δ₀(m)^{1/2}` at a diagonal `m` of Waldspurger's closed chamber `M̄₀⁺` and is
  bi-invariant under `GL_n(𝒪)`;
* `matrixHeight y = log max(entryNorm y, entryNorm y⁻¹)`, Waldspurger's height `σ` for the
  standard embedding.

The module proves that these two functions form `TranslationWeights`.
-/

noncomputable section

open Finset

namespace Langlands.BaseChange

universe u

section Ultrametric

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The ultrametric inequality for finite sums. -/
theorem residueNormalizedAbsoluteValue_sum_le {ι : Type*} (s : Finset ι) (x : ι → F) {C : ℝ}
    (hC : 0 ≤ C) (hx : ∀ i ∈ s, LocalField.residueNormalizedAbsoluteValue F (x i) ≤ C) :
    LocalField.residueNormalizedAbsoluteValue F (∑ i ∈ s, x i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (LocalField.residueNormalizedAbsoluteValue_add_le_max F _ _).trans (max_le ?_ ?_)
    · exact hx a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hx i (Finset.mem_insert_of_mem hi)

end Ultrametric

section Norms

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The largest residue-normalized absolute value of an entry of a square matrix. -/
def entryNorm (A : Matrix (Fin n) (Fin n) F) : ℝ :=
  ⨆ (i : Fin n) (j : Fin n), LocalField.residueNormalizedAbsoluteValue F (A i j)

/-- The largest residue-normalized absolute value of a `d × d` minor of a square matrix, with
rows and columns indexed by `d`-element subsets in increasing order. It is `0` when `n < d`. -/
def minorNorm (d : ℕ) (A : Matrix (Fin n) (Fin n) F) : ℝ :=
  ⨆ (s : {s : Finset (Fin n) // s.card = d}) (t : {t : Finset (Fin n) // t.card = d}),
    LocalField.residueNormalizedAbsoluteValue F (Archimedean.CompoundMinorProduct.minor A s t)

/-- The weight `∏_{0 < d < n} |det y|^{d/n} / minorNorm d y` on `GL_n(F)`. -/
def minorSphericalWeight (y : GeneralLinear n F) : ℝ :=
  ∏ d ∈ Finset.Ioo 0 n,
    LocalField.residueNormalizedAbsoluteValue F (y : Matrix (Fin n) (Fin n) F).det ^
        ((d : ℝ) / n) /
      minorNorm F n d (y : Matrix (Fin n) (Fin n) F)

/-- Waldspurger's height `σ(y) = log ‖y‖` on `GL_n(F)` for the standard embedding, where `‖y‖`
is the largest absolute value of an entry of `y` or of `y⁻¹`. -/
def matrixHeight (y : GeneralLinear n F) : ℝ :=
  Real.log (max (entryNorm F n (y : Matrix (Fin n) (Fin n) F))
    (entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)))

variable {F n}

theorem entryNorm_nonneg (A : Matrix (Fin n) (Fin n) F) : 0 ≤ entryNorm F n A :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg _ _

theorem le_entryNorm (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ entryNorm F n A :=
  le_ciSup_of_le (Finite.bddAbove_range _) i
    (le_ciSup (Finite.bddAbove_range fun j => LocalField.residueNormalizedAbsoluteValue F (A i j)) j)

theorem entryNorm_le {A : Matrix (Fin n) (Fin n) F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ C) :
    entryNorm F n A ≤ C :=
  Real.iSup_le (fun i => Real.iSup_le (fun j => h i j) hC) hC

theorem entryNorm_mul_le (A B : Matrix (Fin n) (Fin n) F) :
    entryNorm F n (A * B) ≤ entryNorm F n A * entryNorm F n B := by
  refine entryNorm_le (mul_nonneg (entryNorm_nonneg A) (entryNorm_nonneg B)) fun i j => ?_
  rw [Matrix.mul_apply]
  refine residueNormalizedAbsoluteValue_sum_le _ _
    (mul_nonneg (entryNorm_nonneg A) (entryNorm_nonneg B)) fun k _ => ?_
  rw [AbsoluteValue.map_mul]
  exact mul_le_mul (le_entryNorm A i k) (le_entryNorm B k j) (AbsoluteValue.nonneg _ _)
    (entryNorm_nonneg A)

theorem entryNorm_one (hn : 0 < n) : entryNorm F n (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  refine le_antisymm (entryNorm_le zero_le_one fun i j => ?_) ?_
  · by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  · have := le_entryNorm (1 : Matrix (Fin n) (Fin n) F) ⟨0, hn⟩ ⟨0, hn⟩
    simpa using this

theorem minorNorm_nonneg (d : ℕ) (A : Matrix (Fin n) (Fin n) F) : 0 ≤ minorNorm F n d A :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg _ _

theorem le_minorNorm {d : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (s t : {s : Finset (Fin n) // s.card = d}) :
    LocalField.residueNormalizedAbsoluteValue F (Archimedean.CompoundMinorProduct.minor A s t) ≤
      minorNorm F n d A :=
  le_ciSup_of_le (Finite.bddAbove_range _) s
    (le_ciSup (Finite.bddAbove_range fun t =>
      LocalField.residueNormalizedAbsoluteValue F (Archimedean.CompoundMinorProduct.minor A s t)) t)

theorem minorNorm_le {d : ℕ} {A : Matrix (Fin n) (Fin n) F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t : {s : Finset (Fin n) // s.card = d},
      LocalField.residueNormalizedAbsoluteValue F (Archimedean.CompoundMinorProduct.minor A s t) ≤
        C) :
    minorNorm F n d A ≤ C :=
  Real.iSup_le (fun s => Real.iSup_le (fun t => h s t) hC) hC

/-- Submultiplicativity of the largest `d × d` minor, from the Cauchy–Binet formula and the
ultrametric inequality. -/
theorem minorNorm_mul_le (d : ℕ) (A B : Matrix (Fin n) (Fin n) F) :
    minorNorm F n d (A * B) ≤ minorNorm F n d A * minorNorm F n d B := by
  have h0 := mul_nonneg (minorNorm_nonneg d A) (minorNorm_nonneg d B)
  refine minorNorm_le h0 fun s t => ?_
  rw [Archimedean.CompoundMinorProduct.minor_mul]
  refine residueNormalizedAbsoluteValue_sum_le _ _ h0 fun w _ => ?_
  rw [AbsoluteValue.map_mul]
  exact mul_le_mul (le_minorNorm A s w) (le_minorNorm B w t) (AbsoluteValue.nonneg _ _)
    (minorNorm_nonneg d A)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The identity matrix has the minor `1` on each diagonal pair of index sets. -/
theorem minor_one_self {d : ℕ} (s : {s : Finset (Fin n) // s.card = d}) :
    Archimedean.CompoundMinorProduct.minor (1 : Matrix (Fin n) (Fin n) F) s s = 1 := by
  rw [← Matrix.diagonal_one, Archimedean.CompoundMinorProduct.minor_diagonal]
  simp

/-- For an invertible matrix and `d ≤ n`, the largest `d × d` minor is positive. -/
theorem minorNorm_pos {d : ℕ} (hd : d ≤ n) (y : GeneralLinear n F) :
    0 < minorNorm F n d (y : Matrix (Fin n) (Fin n) F) := by
  classical
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq
    (by simpa using hd)
  let s' : {s : Finset (Fin n) // s.card = d} := ⟨s, hs⟩
  have hprod : (1 : ℝ) ≤ minorNorm F n d (y : Matrix (Fin n) (Fin n) F) *
      minorNorm F n d ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
    have h1 : Archimedean.CompoundMinorProduct.minor
        ((y : Matrix (Fin n) (Fin n) F) * ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
        s' s' = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
        minor_one_self]
    have h2 := le_minorNorm (F := F)
      ((y : Matrix (Fin n) (Fin n) F) * ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
      s' s'
    rw [h1, AbsoluteValue.map_one] at h2
    exact h2.trans (minorNorm_mul_le d _ _)
  by_contra hle
  have h0 : minorNorm F n d (y : Matrix (Fin n) (Fin n) F) = 0 :=
    le_antisymm (not_lt.mp hle) (minorNorm_nonneg d _)
  rw [h0, zero_mul] at hprod
  exact absurd hprod (by norm_num)

theorem abs_det_pos (y : GeneralLinear n F) :
    0 < LocalField.residueNormalizedAbsoluteValue F (y : Matrix (Fin n) (Fin n) F).det :=
  AbsoluteValue.pos _ (Matrix.GeneralLinearGroup.det_ne_zero y)

theorem minorSphericalWeight_pos (y : GeneralLinear n F) : 0 < minorSphericalWeight F n y := by
  refine Finset.prod_pos fun d hd => ?_
  have hdn : d ≤ n := (Finset.mem_Ioo.mp hd).2.le
  exact div_pos (Real.rpow_pos_of_pos (abs_det_pos y) _) (minorNorm_pos hdn y)

/-- Two-sided translations change the minor weight by a bounded factor. -/
theorem exists_minorSphericalWeight_mul_le (g₁ g₂ : GeneralLinear n F) :
    ∃ C : ℝ, ∀ y : GeneralLinear n F,
      minorSphericalWeight F n (g₁ * y * g₂) ≤ C * minorSphericalWeight F n y := by
  let a : GeneralLinear n F → ℝ := fun y =>
    LocalField.residueNormalizedAbsoluteValue F (y : Matrix (Fin n) (Fin n) F).det
  let m : ℕ → GeneralLinear n F → ℝ := fun d y => minorNorm F n d (y : Matrix (Fin n) (Fin n) F)
  refine ⟨∏ d ∈ Finset.Ioo 0 n, a g₁ ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) *
      m d g₁⁻¹ * m d g₂⁻¹, fun y => ?_⟩
  rw [minorSphericalWeight, minorSphericalWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun d hd => ?_) (fun d hd => ?_)
  · have hdn : d ≤ n := (Finset.mem_Ioo.mp hd).2.le
    exact (div_pos (Real.rpow_pos_of_pos (abs_det_pos _) _) (minorNorm_pos hdn _)).le
  · have hdn : d ≤ n := (Finset.mem_Ioo.mp hd).2.le
    have hm : m d y ≤ m d g₁⁻¹ * m d (g₁ * y * g₂) * m d g₂⁻¹ := by
      have hy : y = g₁⁻¹ * (g₁ * y * g₂) * g₂⁻¹ := by group
      calc m d y = minorNorm F n d (((g₁⁻¹ * (g₁ * y * g₂) * g₂⁻¹ : GeneralLinear n F)) :
            Matrix (Fin n) (Fin n) F) := by rw [← hy]
        _ ≤ m d (g₁⁻¹ * (g₁ * y * g₂)) * m d g₂⁻¹ := by
            simp only [m, Matrix.GeneralLinearGroup.coe_mul]
            exact minorNorm_mul_le d _ _
        _ ≤ m d g₁⁻¹ * m d (g₁ * y * g₂) * m d g₂⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (minorNorm_nonneg d _)
            simp only [m, Matrix.GeneralLinearGroup.coe_mul]
            exact minorNorm_mul_le d _ _
    have hdet : a (g₁ * y * g₂) ^ ((d : ℝ) / n) =
        a g₁ ^ ((d : ℝ) / n) * a y ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) := by
      simp only [a, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, AbsoluteValue.map_mul]
      rw [Real.mul_rpow (mul_nonneg (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _))
          (AbsoluteValue.nonneg _ _),
        Real.mul_rpow (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)]
    have hpos := minorNorm_pos hdn (g₁ * y * g₂)
    have hposy := minorNorm_pos hdn y
    change a (g₁ * y * g₂) ^ ((d : ℝ) / n) / m d (g₁ * y * g₂) ≤
      a g₁ ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) * m d g₁⁻¹ * m d g₂⁻¹ *
        (a y ^ ((d : ℝ) / n) / m d y)
    rw [hdet, div_le_iff₀ hpos]
    have ha1 := Real.rpow_nonneg (AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
      ((g₁ : Matrix (Fin n) (Fin n) F).det)) ((d : ℝ) / n)
    have ha2 := Real.rpow_nonneg (AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
      ((g₂ : Matrix (Fin n) (Fin n) F).det)) ((d : ℝ) / n)
    have hay := Real.rpow_nonneg (AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
      ((y : Matrix (Fin n) (Fin n) F).det)) ((d : ℝ) / n)
    have key : a y ^ ((d : ℝ) / n) * m d y ≤
        a y ^ ((d : ℝ) / n) * (m d g₁⁻¹ * m d (g₁ * y * g₂) * m d g₂⁻¹) :=
      mul_le_mul_of_nonneg_left hm hay
    have hmy : 0 < m d y := hposy
    calc a g₁ ^ ((d : ℝ) / n) * a y ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n)
        = a g₁ ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) * a y ^ ((d : ℝ) / n) := by ring
      _ ≤ a g₁ ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) *
            (a y ^ ((d : ℝ) / n) * (m d g₁⁻¹ * m d (g₁ * y * g₂) * m d g₂⁻¹) / m d y) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha1 ha2)
          rw [le_div_iff₀ hmy]
          exact key
      _ = a g₁ ^ ((d : ℝ) / n) * a g₂ ^ ((d : ℝ) / n) * m d g₁⁻¹ * m d g₂⁻¹ *
            (a y ^ ((d : ℝ) / n) / m d y) * m d (g₁ * y * g₂) := by
          ring

/-- For positive rank, `max (entryNorm y) (entryNorm y⁻¹) ≥ 1`. -/
theorem one_le_max_entryNorm (hn : 0 < n) (y : GeneralLinear n F) :
    1 ≤ max (entryNorm F n (y : Matrix (Fin n) (Fin n) F))
      (entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) := by
  have h := entryNorm_mul_le (y : Matrix (Fin n) (Fin n) F)
    ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
    entryNorm_one hn] at h
  by_contra hlt
  rw [not_le] at hlt
  have h1 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 := lt_of_le_of_lt (le_max_right _ _) hlt
  have h3 : entryNorm F n (y : Matrix (Fin n) (Fin n) F) *
      entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤
      entryNorm F n (y : Matrix (Fin n) (Fin n) F) :=
    mul_le_of_le_one_right (entryNorm_nonneg _) h2.le
  linarith

theorem entryNorm_zero_dim (A : Matrix (Fin 0) (Fin 0) F) : entryNorm F 0 A = 0 := by
  simp [entryNorm]

theorem matrixHeight_zero_dim (y : GeneralLinear 0 F) : matrixHeight F 0 y = 0 := by
  rw [matrixHeight, entryNorm_zero_dim, entryNorm_zero_dim, max_self, Real.log_zero]

theorem matrixHeight_nonneg (y : GeneralLinear n F) : 0 ≤ matrixHeight F n y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [matrixHeight_zero_dim]
  · exact Real.log_nonneg (one_le_max_entryNorm hn y)

theorem matrixHeight_mul_le (g h : GeneralLinear n F) :
    matrixHeight F n (g * h) ≤ matrixHeight F n g + matrixHeight F n h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [matrixHeight_zero_dim]
  · set Mg := max (entryNorm F n (g : Matrix (Fin n) (Fin n) F))
      (entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    set Mh := max (entryNorm F n (h : Matrix (Fin n) (Fin n) F))
      (entryNorm F n ((h⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
    have hMg := one_le_max_entryNorm hn g
    have hMh := one_le_max_entryNorm hn h
    have hle : max (entryNorm F n ((g * h : GeneralLinear n F) : Matrix (Fin n) (Fin n) F))
        (entryNorm F n (((g * h)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) ≤
        Mg * Mh := by
      refine max_le ?_ ?_
      · rw [Matrix.GeneralLinearGroup.coe_mul]
        exact (entryNorm_mul_le _ _).trans
          (mul_le_mul (le_max_left _ _) (le_max_left _ _) (entryNorm_nonneg _)
            (zero_le_one.trans hMg))
      · rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul]
        exact (entryNorm_mul_le _ _).trans
          (by
            rw [mul_comm Mg Mh]
            exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (entryNorm_nonneg _)
              (zero_le_one.trans hMh))
    have hpos := one_le_max_entryNorm hn (g * h)
    calc matrixHeight F n (g * h) ≤ Real.log (Mg * Mh) :=
          Real.log_le_log (zero_lt_one.trans_le hpos) hle
      _ = matrixHeight F n g + matrixHeight F n h :=
          Real.log_mul (zero_lt_one.trans_le hMg).ne' (zero_lt_one.trans_le hMh).ne'

/-- The minor weight and the height satisfy the hypotheses `TranslationWeights` of the
Library's treatment of the Harish-Chandra Schwartz space. -/
theorem translationWeights :
    HarishChandraSchwartz.TranslationWeights (minorSphericalWeight F n) (matrixHeight F n) where
  pos := minorSphericalWeight_pos
  nonneg := matrixHeight_nonneg
  bound := ⟨0, fun g₁ g₂ => by
    obtain ⟨C, hC⟩ := exists_minorSphericalWeight_mul_le (F := F) g₁ g₂
    exact ⟨C, fun g => by simpa using hC g⟩⟩
  heightBound := HarishChandraSchwartz.heightTranslationBound_of_le_add matrixHeight_nonneg
    matrixHeight_mul_le

end Norms

end Langlands.BaseChange

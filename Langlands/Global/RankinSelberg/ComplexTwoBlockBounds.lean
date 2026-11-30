import Langlands.Global.RankinSelberg.ComplexTwoBlockChamberIdentity
import Langlands.Global.RankinSelberg.ComplexLocalMatrixMajorant
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Bounds on the open cell

On the open cell `g = w u'(X)` of `GL_N(ℂ)`, `N = r + t + 2`, the heights of the diagonal blocks of
the Levi part `m(g)` of `g κ̂(g)⁻¹` grow at most linearly in `ρ(X) = 1 + ∑ ‖X_ij‖²`, the modulus
satisfies `δ_P(m(g)) ≤ ρ(X)^(-N)`, and powers `ρ(X)^(-k)` with `k > (r + 1)(t + 1)` are integrable
for the product measure on the columns of `X`. -/

noncomputable section

open MeasureTheory Matrix
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockBounds

open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseOrthPart)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus openCellWeyl openCellUnipotent
  heightPower leviModulus_pos)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexJacquet (max_complexMatrixHeight_mul_le complexMatrixHeight_nonneg)
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockUnipotentMeasure (columnMeasure columnsMatrix)
open ComplexTwoBlockChamberIdentity (openCell)
open ComplexTwoBlockLevi
open ComplexTwoBlockSection
open ComplexTwoBlockSmooth (sqrt_leviModulus_leviPart sqrtModulusMatrix contDiffOn_sqrtModulusMatrix)
open ComplexCompactProfileFamily (IsCompactProfile)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure rowMeasure)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter)

variable {r t : ℕ}

/-! ### Heights -/

theorem sum_norm_sq_row_unitary {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∑ l, ‖(k : Matrix (Fin n) (Fin n) ℂ) i l‖ ^ 2 = 1 := by
  have hk : (k : Matrix (Fin n) (Fin n) ℂ) * star (k : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp k.2
  have h := congrFun (congrFun hk i) i
  rw [mul_apply, one_apply_eq] at h
  have h' : ∑ l, ((‖(k : Matrix (Fin n) (Fin n) ℂ) i l‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h'

theorem norm_entry_le_one_of_unitary {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    ‖(k : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
  have hs := sum_norm_sq_row_unitary k i
  have hle := Finset.single_le_sum (f := fun l => ‖(k : Matrix (Fin n) (Fin n) ℂ) i l‖ ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hs] at hle
  nlinarith [norm_nonneg ((k : Matrix (Fin n) (Fin n) ℂ) i j)]

theorem complexMatrixHeight_unitary_le {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) :
    complexMatrixHeight (Unitary.toUnits k) ≤ 2 * (n : ℝ) ^ 2 := by
  unfold complexMatrixHeight
  have hinv : ((Unitary.toUnits k)⁻¹ : Langlands.GeneralLinear n ℂ) = Unitary.toUnits k⁻¹ :=
    (map_inv _ _).symm
  have hterm : ∀ i j : Fin n, ‖((Unitary.toUnits k : Langlands.GeneralLinear n ℂ) :
      Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 + ‖(((Unitary.toUnits k)⁻¹ : Langlands.GeneralLinear n ℂ) :
        Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 ≤ 2 := by
    intro i j
    rw [hinv]
    have h1 := norm_entry_le_one_of_unitary k i j
    have h2 := norm_entry_le_one_of_unitary k⁻¹ i j
    change ‖(k : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 + ‖((k⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 ≤ 2
    nlinarith [norm_nonneg ((k : Matrix (Fin n) (Fin n) ℂ) i j),
      norm_nonneg (((k⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j)]
  calc ∑ i, ∑ j, _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 2 * (n : ℝ) ^ 2 := by simp; ring

/-- A sum over a diagonal block is bounded by the sum over all positions. -/
theorem sum_block_le {f : Fin (r + t + 2) → Fin (r + t + 2) → ℝ} (hf : ∀ p q, 0 ≤ f p q) :
    (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        f (blockEquiv r t (Sum.inl i)) (blockEquiv r t (Sum.inl j)) ≤ ∑ p, ∑ q, f p q) ∧
      (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        f (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) ≤ ∑ p, ∑ q, f p q) := by
  have hrow : ∀ p, (∑ j : Fin (r + 1), f p (blockEquiv r t (Sum.inl j)) ≤ ∑ q, f p q) ∧
      (∑ j : Fin (t + 1), f p (blockEquiv r t (Sum.inr j)) ≤ ∑ q, f p q) := fun p => by
    rw [sum_blockEquiv (fun q => f p q)]
    constructor
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hf _ _)
    · exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf _ _)
  rw [sum_blockEquiv (fun p => ∑ q, f p q)]
  constructor
  · refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => (hrow _).1) ?_
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ => hf _ _
  · refine le_add_of_nonneg_of_le ?_ (Finset.sum_le_sum fun i _ => (hrow _).2)
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ => hf _ _

theorem levi₁_inv_apply (g : Langlands.GeneralLinear (r + t + 2) ℂ) (i j : Fin (r + 1)) :
    (((levi₁ (leviPart g))⁻¹ : Langlands.GeneralLinear (r + 1) ℂ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) i j =
      (((borelPart g)⁻¹ : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)
        (blockEquiv r t (Sum.inl i)) (blockEquiv r t (Sum.inl j)) := by
  have h : (levi₁ (leviPart g))⁻¹ = levi₁ ((blockShape r t).leviProjection ℂ
      ⟨borelPart g, borelPart_mem_parabolic g⟩⁻¹) := by
    rw [map_inv]
    rfl
  rw [h, ← blockShape_index_zero, ← blockShape_index_zero]
  rfl

theorem levi₂_inv_apply (g : Langlands.GeneralLinear (r + t + 2) ℂ) (i j : Fin (t + 1)) :
    (((levi₂ (leviPart g))⁻¹ : Langlands.GeneralLinear (t + 1) ℂ) :
        Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) i j =
      (((borelPart g)⁻¹ : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)
        (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) := by
  have h : (levi₂ (leviPart g))⁻¹ = levi₂ ((blockShape r t).leviProjection ℂ
      ⟨borelPart g, borelPart_mem_parabolic g⟩⁻¹) := by
    rw [map_inv]
    rfl
  rw [h, ← blockShape_index_one, ← blockShape_index_one]
  rfl

theorem levi₁_apply (g : Langlands.GeneralLinear (r + t + 2) ℂ) (i j : Fin (r + 1)) :
    ((levi₁ (leviPart g) : Langlands.GeneralLinear (r + 1) ℂ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) i j =
      ((borelPart g : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)
        (blockEquiv r t (Sum.inl i)) (blockEquiv r t (Sum.inl j)) := by
  rw [← blockShape_index_zero, ← blockShape_index_zero]
  rfl

theorem levi₂_apply (g : Langlands.GeneralLinear (r + t + 2) ℂ) (i j : Fin (t + 1)) :
    ((levi₂ (leviPart g) : Langlands.GeneralLinear (t + 1) ℂ) :
        Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) i j =
      ((borelPart g : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)
        (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) := by
  rw [← blockShape_index_one, ← blockShape_index_one]
  rfl

theorem height_levi_le (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    complexMatrixHeight (levi₁ (leviPart g)) ≤ complexMatrixHeight (borelPart g) ∧
      complexMatrixHeight (levi₂ (leviPart g)) ≤ complexMatrixHeight (borelPart g) := by
  have hb := sum_block_le (r := r) (t := t)
    (f := fun p q => ‖((borelPart g : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) p q‖ ^ 2 +
        ‖(((borelPart g)⁻¹ : Langlands.GeneralLinear (r + t + 2) ℂ) :
          Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) p q‖ ^ 2) fun p q => by positivity
  unfold complexMatrixHeight
  constructor
  · simp only [levi₁_apply, levi₁_inv_apply]
    exact hb.1
  · simp only [levi₂_apply, levi₂_inv_apply]
    exact hb.2

theorem max_height_borelPart_le (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    max 1 (complexMatrixHeight (borelPart g)) ≤
      max 1 (complexMatrixHeight g) * (2 * ((r + t + 2 : ℕ) : ℝ) ^ 2) := by
  have h := max_complexMatrixHeight_mul_le g (Unitary.toUnits (phaseOrthPart g))⁻¹
  have hk : (Unitary.toUnits (phaseOrthPart g))⁻¹ = Unitary.toUnits (phaseOrthPart g)⁻¹ :=
    (map_inv _ _).symm
  have hle : max 1 (complexMatrixHeight ((Unitary.toUnits (phaseOrthPart g))⁻¹)) ≤
      2 * ((r + t + 2 : ℕ) : ℝ) ^ 2 := by
    rw [hk]
    refine max_le ?_ (complexMatrixHeight_unitary_le _)
    have : (1 : ℝ) ≤ ((r + t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + t + 2)
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans (le_max_left _ _)))

/-- The heights of the Levi blocks are bounded linearly by the height of `g`. -/
theorem max_height_levi_le (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    max 1 (complexMatrixHeight (levi₁ (leviPart g))) ≤
        max 1 (complexMatrixHeight g) * (2 * ((r + t + 2 : ℕ) : ℝ) ^ 2) ∧
      max 1 (complexMatrixHeight (levi₂ (leviPart g))) ≤
        max 1 (complexMatrixHeight g) * (2 * ((r + t + 2 : ℕ) : ℝ) ^ 2) := by
  have hb := max_height_borelPart_le g
  exact ⟨(max_le_max le_rfl (height_levi_le g).1).trans hb,
    (max_le_max le_rfl (height_levi_le g).2).trans hb⟩

/-! ### The open cell -/

/-- `ρ(Y) = 1 + ∑ ‖Y_ij‖²`. -/
def rho (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) : ℝ := 1 + ∑ i, ∑ j, ‖Y i j‖ ^ 2

theorem one_le_rho (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) : 1 ≤ rho Y := by
  unfold rho
  have : 0 ≤ ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by positivity
  linarith

theorem openCellWeyl_mem_unitary :
    ((openCellWeyl ℂ r t : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) ∈ Matrix.unitaryGroup (Fin (r + t + 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, openCellWeyl_val, star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.mul_one, zero_add,
    add_zero]
  rw [fromBlocks_one, submatrix_one_equiv]

theorem sum_norm_sq_openCellUnipotent (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :
    ∑ p, ∑ q, ‖((openCellUnipotent ℂ r t Y : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) p q‖ ^ 2 =
      ((r + t + 2 : ℕ) : ℝ) + ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [openCellUnipotent_val]
  simp only [submatrix_apply]
  rw [← (swapBlockEquiv r t).sum_comp]
  simp only [Equiv.symm_apply_apply]
  have hinner : ∀ x : Fin (t + 1) ⊕ Fin (r + 1), ∑ q : Fin (r + t + 2),
      ‖fromBlocks 1 Y 0 1 x ((swapBlockEquiv r t).symm q)‖ ^ 2 =
        ∑ y : Fin (t + 1) ⊕ Fin (r + 1), ‖fromBlocks 1 Y 0 1 x y‖ ^ 2 := fun x => by
    rw [← (swapBlockEquiv r t).sum_comp]
    simp only [Equiv.symm_apply_apply]
  simp only [hinner, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero]
  simp only [Finset.sum_add_distrib, one_apply, apply_ite, norm_one, norm_zero,
    zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
  have hid : ∀ n : ℕ, ∑ x : Fin n, ∑ y : Fin n, (if x = y then (1 : ℝ) else 0) ^ 2 = n := by
    intro n
    simp [ite_pow, Finset.sum_ite_eq]
  rw [hid, hid]
  push_cast
  ring

theorem complexMatrixHeight_openCellUnipotent (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :
    complexMatrixHeight (openCellUnipotent ℂ r t Y) =
      2 * ((r + t + 2 : ℕ) : ℝ) + 2 * ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  have hinv : (openCellUnipotent ℂ r t Y)⁻¹ = openCellUnipotent ℂ r t (-Y) := by
    unfold openCellUnipotent
    rw [← map_inv, Shahidi.intertwiningUnipotent_neg]
  unfold complexMatrixHeight
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hinv,
    sum_norm_sq_openCellUnipotent, sum_norm_sq_openCellUnipotent]
  simp only [Matrix.neg_apply, norm_neg]
  ring

theorem max_height_openCell_le (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :
    max 1 (complexMatrixHeight (openCellWeyl ℂ r t * openCellUnipotent ℂ r t Y)) ≤
      4 * ((r + t + 2 : ℕ) : ℝ) ^ 3 * rho Y := by
  have hN : (1 : ℝ) ≤ ((r + t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + t + 2)
  have hw : openCellWeyl ℂ r t = Unitary.toUnits ⟨_, openCellWeyl_mem_unitary⟩ := Units.ext rfl
  have h1 : max 1 (complexMatrixHeight (openCellWeyl ℂ r t)) ≤ 2 * ((r + t + 2 : ℕ) : ℝ) ^ 2 := by
    refine max_le (by nlinarith) ?_
    rw [hw]
    exact complexMatrixHeight_unitary_le _
  have h2 : max 1 (complexMatrixHeight (openCellUnipotent ℂ r t Y)) ≤
      2 * ((r + t + 2 : ℕ) : ℝ) * rho Y := by
    rw [complexMatrixHeight_openCellUnipotent]
    have hs : 0 ≤ ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by positivity
    refine max_le ?_ ?_
    · unfold rho; nlinarith
    · unfold rho; nlinarith
  calc _ ≤ max 1 (complexMatrixHeight (openCellWeyl ℂ r t)) *
        max 1 (complexMatrixHeight (openCellUnipotent ℂ r t Y)) := max_complexMatrixHeight_mul_le _ _
    _ ≤ (2 * ((r + t + 2 : ℕ) : ℝ) ^ 2) * (2 * ((r + t + 2 : ℕ) : ℝ) * rho Y) :=
        mul_le_mul h1 h2 (zero_le_one.trans (le_max_left _ _)) (by nlinarith)
    _ = 4 * ((r + t + 2 : ℕ) : ℝ) ^ 3 * rho Y := by ring

/-- The modulus of the Levi part on the open cell. -/
theorem leviModulus_openCell_le (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ) :
    leviModulus ℂ r t (leviPart (openCellWeyl ℂ r t * openCellUnipotent ℂ r t Y)) ≤
      (rho Y ^ (r + t + 2))⁻¹ := by
  set g := openCellWeyl ℂ r t * openCellUnipotent ℂ r t Y
  have hpk : (⟨borelPart g, borelPart_mem_parabolic g⟩ : (blockShape r t).parabolic ℂ).val *
      Unitary.toUnits (phaseOrthPart g) = openCellWeyl ℂ r t * openCellUnipotent ℂ r t Y :=
    borelPart_mul g
  have hk : Unitary.toUnits (phaseOrthPart g) ∈ Langlands.Archimedean.unitaryCompact ℂ (r + t + 2) :=
    (phaseOrthPart g).2
  have h1 := leviModulus_openCell hk hpk
  have h2 := norm_det_levi_one_sq hk hpk
  have h3 := one_add_sum_norm_sq_le_det Y
  change leviModulus ℂ r t (leviPart g) = _ at h1
  rw [h1, Complex.finrank_real_complex, pow_mul']
  change _ ≤ (rho Y ^ (r + t + 2))⁻¹
  have hle : rho Y ≤ ‖((levi₂ ((blockShape r t).leviProjection ℂ
      ⟨borelPart g, borelPart_mem_parabolic g⟩) : Langlands.GeneralLinear (t + 1) ℂ) :
        Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ 2 := by
    rw [h2]
    exact h3
  have hpos : 0 < rho Y := zero_lt_one.trans_le (one_le_rho Y)
  exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hle _)

/-! ### The section on compact sets of exponents -/

/-- A uniform bound for the induced section for exponents in compact sets. -/
theorem exists_inducedSection_bound (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ)
    {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
    {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hφ : IsCompactProfile (join l₁ l₂) φ)
    {Q₁ : Set (Fin (r + 1) → ℂ)} {Q₂ : Set (Fin (t + 1) → ℂ)} (hQ₁ : IsCompact Q₁)
    (hQ₂ : IsCompact Q₂) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, ∀ g : Langlands.GeneralLinear (r + t + 2) ℂ,
      ‖inducedSection μ a hφ q₁ q₂ g‖ ≤
        C * Real.sqrt (leviModulus ℂ r t (leviPart g)) * max 1 (complexMatrixHeight g) ^ M := by
  obtain ⟨K', e, he, hrep⟩ := exists_translatesReproducing hφ
  obtain ⟨Cφ, hCφ⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (Matrix.unitaryGroup (Fin (r + t + 2)) ℂ))).exists_bound_of_continuousOn hφ.1.continuousOn
  have hb : ∀ k, ∃ (C : ℝ) (M : ℕ), ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, ∀ m : (blockShape r t).Levi ℂ,
      ‖leviFunctional μ a hφ q₁ q₂ ⟨e k, he k⟩ m‖ ≤
        C * (max 1 (complexMatrixHeight (levi₁ m)) * max 1 (complexMatrixHeight (levi₂ m))) ^ M :=
    fun k => exists_leviFunctional_bound μ a hφ hQ₁ hQ₂ _
  choose C M hCM using hb
  set c : ℝ := 2 * ((r + t + 2 : ℕ) : ℝ) ^ 2
  have hc : 1 ≤ c := by
    have : (1 : ℝ) ≤ ((r + t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + t + 2)
    simp only [c]
    nlinarith
  let Mt : ℕ := ∑ k ∈ K', 2 * M k
  refine ⟨max 0 Cφ * ∑ k ∈ K', max 0 (C k) * (c * c) ^ M k, Mt, by positivity,
    fun q₁ hq₁ q₂ hq₂ g => ?_⟩
  set H := max 1 (complexMatrixHeight g)
  have hH : 1 ≤ H := le_max_left _ _
  have hlev := max_height_levi_le g
  rw [inducedSection, sectionMap_expand μ a hφ q₁ q₂ _ K' e he hrep g]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hφk : ‖φ (k * phaseOrthPart g)‖ ≤ max 0 Cφ :=
    (hCφ _ (Set.mem_univ _)).trans (le_max_right _ _)
  have hΛ := hCM k q₁ hq₁ q₂ hq₂ (leviPart g)
  have hprod : max 1 (complexMatrixHeight (levi₁ (leviPart g))) *
      max 1 (complexMatrixHeight (levi₂ (leviPart g))) ≤ (c * c) * H ^ 2 := by
    calc _ ≤ (H * c) * (H * c) := mul_le_mul hlev.1 hlev.2 (by positivity) (by positivity)
      _ = (c * c) * H ^ 2 := by ring
  have hpowM : ((c * c) * H ^ 2) ^ M k ≤ (c * c) ^ M k * H ^ Mt := by
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH ?_) (by positivity)
    exact Finset.single_le_sum (f := fun k => 2 * M k) (fun _ _ => Nat.zero_le _) hk |>.trans_eq'
      (by ring)
  have hsq : 0 ≤ Real.sqrt (leviModulus ℂ r t (leviPart g)) := Real.sqrt_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq]
  calc ‖φ (k * phaseOrthPart g)‖ * (Real.sqrt (leviModulus ℂ r t (leviPart g)) *
        ‖leviFunctional μ a hφ q₁ q₂ ⟨e k, he k⟩ (leviPart g)‖)
      ≤ max 0 Cφ * (Real.sqrt (leviModulus ℂ r t (leviPart g)) *
        (max 0 (C k) * ((c * c) ^ M k * H ^ Mt))) := by
        refine mul_le_mul hφk (mul_le_mul_of_nonneg_left (hΛ.trans ?_) hsq) (by positivity)
          (le_max_left _ _)
        refine mul_le_mul (le_max_right _ _) ((pow_le_pow_left₀ (by positivity) hprod _).trans
          hpowM) (by positivity) (le_max_left _ _)
    _ = max 0 Cφ * (max 0 (C k) * (c * c) ^ M k) * Real.sqrt (leviModulus ℂ r t (leviPart g)) *
        H ^ Mt := by ring

/-! ### Continuity on the open cell -/

theorem continuous_columnsMatrix :
    Continuous (columnsMatrix (r := r) (t := t)) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)

theorem continuous_openCellUnipotent :
    Continuous (fun Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ => openCellUnipotent ℂ r t Y) := by
  have hval : ∀ Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ,
      ((openCellUnipotent ℂ r t Y : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
        (fromBlocks 1 Y 0 1).submatrix (swapBlockEquiv r t).symm (swapBlockEquiv r t).symm :=
    openCellUnipotent_val
  have hcont : Continuous (fun Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ =>
      (fromBlocks (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) Y 0 1).submatrix
        (swapBlockEquiv r t).symm (swapBlockEquiv r t).symm) := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [submatrix_apply]
    rcases (swapBlockEquiv r t).symm p with i | i <;> rcases (swapBlockEquiv r t).symm q with j | j
    · exact continuous_const
    · exact (continuous_apply j).comp (continuous_apply i)
    · exact continuous_const
    · exact continuous_const
  have hinv : ∀ Y : Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ,
      (openCellUnipotent ℂ r t Y)⁻¹ = openCellUnipotent ℂ r t (-Y) := fun Y => by
    unfold openCellUnipotent
    rw [← map_inv, Shahidi.intertwiningUnipotent_neg]
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous (fun Y => ((openCellUnipotent ℂ r t Y : Langlands.GeneralLinear (r + t + 2) ℂ) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ))
    simp only [hval]
    exact hcont
  · simp only [hinv, hval]
    exact hcont.comp continuous_neg

theorem continuous_openCell :
    Continuous (fun X : Fin (r + 1) → Fin (t + 1) → ℂ => openCell X) :=
  continuous_const.mul (continuous_openCellUnipotent.comp continuous_columnsMatrix)

theorem continuous_log_leviModulus :
    Continuous (fun g : Langlands.GeneralLinear (r + t + 2) ℂ =>
      Real.log (leviModulus ℂ r t (leviPart g))) := by
  have hs : Continuous (fun g : Langlands.GeneralLinear (r + t + 2) ℂ =>
      sqrtModulusMatrix (r := r) (t := t) (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)) := by
    have h := (contDiffOn_sqrtModulusMatrix (r := r) (t := t)).continuousOn
    have h' : ContinuousOn (fun y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ =>
        sqrtModulusMatrix (r := r) (t := t) y) {y | IsUnit y} :=
      (Complex.continuous_re.comp_continuousOn h).congr fun y _ => by simp
    exact h'.comp_continuous Units.continuous_val fun g => Units.isUnit g
  have hδ : ∀ g : Langlands.GeneralLinear (r + t + 2) ℂ, leviModulus ℂ r t (leviPart g) =
      sqrtModulusMatrix (r := r) (t := t) (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) ^ 2 :=
    fun g => by
      rw [← sqrt_leviModulus_leviPart, Real.sq_sqrt (leviModulus_pos _).le]
  simp only [hδ]
  refine Continuous.log (f := fun g : Langlands.GeneralLinear (r + t + 2) ℂ =>
    sqrtModulusMatrix (r := r) (t := t) (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) ^ 2)
    (hs.pow 2) fun g => ?_
  rw [← hδ]
  exact (leviModulus_pos _).ne'

theorem continuous_heightPower (s : ℂ) :
    Continuous (fun g : Langlands.GeneralLinear (r + t + 2) ℂ => heightPower ℂ r t s g) := by
  simp only [heightPower_eq_leviPart]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_log_leviModulus)).cexp

/-! ### Integrability -/

instance (μ : AdditiveHaarMeasure ℂ) : (columnMeasure μ r t).IsAddHaarMeasure := by
  have : SigmaFinite μ.measure := inferInstance
  have : (Measure.pi fun _ : Fin (t + 1) => μ.measure).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have : SigmaFinite (Measure.pi fun _ : Fin (t + 1) => μ.measure) := inferInstance
  unfold columnMeasure rowMeasure
  exact Measure.pi.isAddHaarMeasure _

theorem rho_columnsMatrix (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    rho (columnsMatrix X) = 1 + ∑ j, ∑ i, ‖X j i‖ ^ 2 := by
  unfold rho columnsMatrix
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]

theorem one_add_norm_sq_le_rho (X : Fin (r + 1) → Fin (t + 1) → ℂ) :
    (1 + ‖X‖) ^ 2 ≤ 2 * rho (columnsMatrix X) := by
  rw [rho_columnsMatrix]
  set S := ∑ j, ∑ i, ‖X j i‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have hX : ‖X‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖X j i‖ ^ 2 ≤ ∑ i', ‖X j i'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ‖X j i'‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
      _ ≤ S := Finset.single_le_sum (f := fun j' => ∑ i', ‖X j' i'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hX2 : ‖X‖ ^ 2 ≤ S := by
    calc ‖X‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
      _ = S := Real.sq_sqrt hS
  nlinarith [norm_nonneg X, sq_nonneg (1 - ‖X‖)]

theorem integrable_rho_rpow (μ : AdditiveHaarMeasure ℂ) {k : ℝ}
    (hk : (((r + 1) * (t + 1) : ℕ) : ℝ) < k) :
    Integrable (fun X : Fin (r + 1) → Fin (t + 1) → ℂ => rho (columnsMatrix X) ^ (-k))
      (columnMeasure μ r t) := by
  have hk0 : 0 ≤ k := le_trans (by positivity) hk.le
  have hfin : (Module.finrank ℝ (Fin (r + 1) → Fin (t + 1) → ℂ) : ℝ) < 2 * k := by
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast at hk ⊢
    nlinarith
  have hint := (integrable_one_add_norm (μ := columnMeasure μ r t) hfin).const_mul (2 ^ k)
  refine hint.mono' ?_ (ae_of_all _ fun X => ?_)
  · refine (Continuous.aestronglyMeasurable ?_)
    refine Continuous.rpow_const ?_ fun X => Or.inl (zero_lt_one.trans_le (one_le_rho _)).ne'
    unfold rho
    exact continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp
        continuous_columnsMatrix)).norm).pow 2)
  · have hρ := one_add_norm_sq_le_rho X
    have hρpos : 0 < rho (columnsMatrix X) := zero_lt_one.trans_le (one_le_rho _)
    have h1 : 0 < 1 + ‖X‖ := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hρpos.le _)]
    -- ρ^(-k) ≤ ((1 + ‖X‖)^2 / 2)^(-k) = 2^k (1 + ‖X‖)^(-2k)
    have hle : ((1 + ‖X‖) ^ 2 / 2) ≤ rho (columnsMatrix X) := by linarith
    calc rho (columnsMatrix X) ^ (-k) ≤ ((1 + ‖X‖) ^ 2 / 2) ^ (-k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = 2 ^ k * (1 + ‖X‖) ^ (-(2 * k)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul h1.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
          push_cast
          ring_nf

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockBounds

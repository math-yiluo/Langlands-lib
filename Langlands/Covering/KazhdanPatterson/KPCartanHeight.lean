import Langlands.BaseChange.WeylTorusOrbitalSection
import Langlands.JacquetLanglands.EssentiallySquareIntegrable

/-! # Matrix height on a Cartan lattice with scalar correction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands
open scoped NNReal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

local notation "G" => GeneralLinear r F
local notation "A" => LocalField.residueNormalizedAbsoluteValue F
local notation "δ" => determinantNorm F r

/-- The extra logarithmic term bounds the height cost of a determinant-normalizing scalar. -/
def determinantAdjustedHeight (g : G) : ℝ :=
  matrixHeight F r g + |Real.log ((δ g : ℝ≥0) : ℝ)|

theorem continuous_determinantAdjustedHeight (hr : 0 < r) :
    Continuous (determinantAdjustedHeight (F := F) (r := r)) := by
  have h := (determinantNorm_isLocallyConstant F r).comp
    (fun x : ℝ≥0ˣ => |Real.log ((x : ℝ≥0) : ℝ)|)
  exact (continuous_matrixHeight_of_pos hr).add h.continuous

theorem determinantAdjustedHeight_mul_le (g h : G) :
    determinantAdjustedHeight (g * h) ≤ determinantAdjustedHeight g + determinantAdjustedHeight h := by
  have hp (x : G) : ((δ x : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  unfold determinantAdjustedHeight
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul (hp _) (hp _), add_add_add_comm
    (matrixHeight F r g)]
  exact add_le_add (matrixHeight_mul_le g h) (abs_add_le _ _)

private theorem entryNorm_scalar_le (a : Fˣ) :
    entryNorm F r (GeneralLinear.scalar a : G).val ≤ A a := by
  refine entryNorm_le (AbsoluteValue.nonneg _ _) fun i j => ?_
  change A (Matrix.diagonal (fun _ : Fin r => (a : F)) i j) ≤ A a
  by_cases h : i = j
  · simp [h]
  · rw [Matrix.diagonal_apply_ne _ h, map_zero]
    exact AbsoluteValue.nonneg _ _

theorem matrixHeight_mul_scalar_le_determinantAdjustedHeight (hr : 0 < r) (g : G) (a : Fˣ)
    (hg : δ (g * GeneralLinear.scalar a) = 1) :
    matrixHeight F r (g * GeneralLinear.scalar a) ≤ determinantAdjustedHeight g := by
  refine (matrixHeight_mul_le _ _).trans (add_le_add le_rfl ?_)
  have hd : GeneralLinear.determinant (GeneralLinear.scalar a : G) = a ^ r := by
    ext
    simp [GeneralLinear.determinant, GeneralLinear.scalar]
  have he : δ g = (δ (GeneralLinear.scalar a))⁻¹ := eq_inv_of_mul_eq_one_left (by
    rwa [map_mul] at hg)
  rw [he, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, abs_neg,
    determinantNorm_coe, hd, Units.val_pow_eq_pow_val, map_pow, Real.log_pow, abs_mul,
    Nat.abs_cast]
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine le_trans (b := |Real.log (A a)|) ?_ (le_mul_of_one_le_left (abs_nonneg _) h1)
  unfold matrixHeight
  refine (Real.log_le_log (zero_lt_one.trans_le (one_le_max_entryNorm hr _))
    (max_le_max (entryNorm_scalar_le a) (show _ ≤ A (↑(a⁻¹) : F) from ?_))).trans ?_
  · rw [← map_inv]
    exact entryNorm_scalar_le a⁻¹
  · rw [Units.val_inv_eq_inv_val, map_inv₀]
    rcases le_total (A a) (A a)⁻¹ with h | h
    · rw [max_eq_right h, Real.log_inv]
      exact neg_le_abs _
    · rw [max_eq_left h]
      exact le_abs_self _

variable {I : Type} [Fintype I]

private theorem lattice_height_le [DecidableEq I] (τ : Multiplicative (I → ℕ) →* G)
    {C : ℝ} (h1 : determinantAdjustedHeight (1 : G) ≤ C)
    (hC : ∀ i, determinantAdjustedHeight (τ (.ofAdd (Pi.single i 1))) ≤ C)
    (d : I → ℕ) :
    determinantAdjustedHeight (τ (.ofAdd d)) ≤ C * (1 + ↑(∑ i, d i)) := by
  by_cases hd : ∀ i, d i = 0
  · have he : d = 0 := funext hd
    simpa [he] using h1
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  let e := d - Pi.single i 1
  have he : e + Pi.single i 1 = d := by
    apply tsub_add_cancel_of_le
    intro j
    by_cases hj : j = i
    · simpa [hj] using (show 1 ≤ d i from Nat.pos_of_ne_zero hi)
    · simp [Pi.single_eq_of_ne hj]
  have hs : (∑ j, e j) + 1 = ∑ j, d j := by
    simpa [Finset.sum_add_distrib, Pi.single_apply] using
      congrArg (fun x : I → ℕ => ∑ j, x j) he
  have hlt : ∑ j, e j < ∑ j, d j := by omega
  have ih := lattice_height_le τ h1 hC e
  rw [← hs, Nat.cast_add, Nat.cast_one, ← he, ofAdd_add, map_mul]
  exact (determinantAdjustedHeight_mul_le _ _).trans ((add_le_add ih (hC i)).trans_eq (by ring))
termination_by ∑ i, d i

/-- On compact translates of a finitely generated positive lattice, a scalar placing
the product in the determinant norm kernel gives at most linear height growth. -/
theorem exists_matrixHeight_cartan_bound (hr : 0 < r) (τ : Multiplicative (I → ℕ) →* G)
    {K S : Set G} (hK : IsCompact K) (hS : S.Finite) :
    ∃ c : ℝ, ∀ (d : I → ℕ) (k₁ k₂ t : G) (a : Fˣ), k₁ ∈ K → k₂ ∈ K → t ∈ S →
      δ (k₁ * τ (.ofAdd d) * t * k₂ * GeneralLinear.scalar a) = 1 →
      1 + matrixHeight F r (k₁ * τ (.ofAdd d) * t * k₂ * GeneralLinear.scalar a) ≤
        c * (1 + ↑(∑ i, d i)) := by
  classical
  let b := fun i : I => τ (.ofAdd (Pi.single i 1))
  have hc : IsCompact (K ∪ S ∪ Set.range b ∪ {1}) :=
    ((hK.union hS.isCompact).union (Set.finite_range b).isCompact).union isCompact_singleton
  obtain ⟨C, hC⟩ := hc.bddAbove_image (continuous_determinantAdjustedHeight hr).continuousOn
  have h (g : G) (hg : g ∈ K ∪ S ∪ Set.range b ∪ {1}) : determinantAdjustedHeight g ≤ C :=
    hC (Set.mem_image_of_mem _ hg)
  have h1 := h 1 (by simp)
  have h0 : 0 ≤ C := le_trans (add_nonneg (matrixHeight_nonneg _) (abs_nonneg _)) h1
  have hb (i : I) := h (b i) (by exact .inl (.inr (Set.mem_range_self _)))
  refine ⟨1 + 4 * C, fun d k₁ k₂ t a hk₁ hk₂ ht hg => ?_⟩
  have hl := lattice_height_le τ h1 hb d
  refine (add_le_add le_rfl (matrixHeight_mul_scalar_le_determinantAdjustedHeight hr _ _ hg)).trans ?_
  have hk (k : G) (hk : k ∈ K) := h k (.inl (.inl (.inl hk)))
  have ht' := h t (.inl (.inl (.inr ht)))
  have hprod := (determinantAdjustedHeight_mul_le _ _).trans
    (add_le_add ((determinantAdjustedHeight_mul_le _ _).trans
      (add_le_add ((determinantAdjustedHeight_mul_le _ _).trans
        (add_le_add (hk _ hk₁) hl)) ht')) (hk _ hk₂))
  have hn : (0 : ℝ) ≤ ↑(∑ i, d i) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h0 hn]

end Langlands.KazhdanPatterson

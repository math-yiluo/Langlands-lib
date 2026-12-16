import Langlands.Covering.KazhdanPatterson.KPAffineRotation
import Langlands.BaseChange.IwahoriSliceTrace

/-! # Normalizing a matrix into the Iwahori order by scalars and rotations -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open private rotDiag from Langlands.Covering.KazhdanPatterson.KPAffineRotation

variable {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} {ϖ : Fˣ}
local notation "G" => GeneralLinear (m+1) F

namespace kpAffineRotation

omit [ValuativeRel F] in
theorem scalar_entry (z : Fˣ) (g : G) (i j : Fin (m+1)) :
    (scalar z * g : G) i j = (z : F) * g i j := by
  change (Matrix.scalar (Fin (m+1)) (z : F) * g.val) i j = _
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

private theorem scale (hϖ : IsUniformizingElement (valuation F) ϖ) (g : G) :
    ∃ z : Fˣ, IsIwahoriOrder (scalar z * g).val := by
  obtain ⟨⟨i,j⟩, _, h⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin (m+1) × Fin (m+1) => valuation F (g p.1 p.2)) Finset.univ_nonempty
  have hb (a b : Fin (m+1)) : valuation F (g a b) ≤ valuation F (g i j) := h (a,b) (by simp)
  by_cases he : g i j = 0
  · refine ⟨1, fun a b => ?_⟩
    rw [map_one, one_mul]
    have hl : valuation F (g a b) < 1 := lt_of_le_of_lt (hb a b) (by simp [he])
    exact ⟨hl.le, fun _ => hl⟩
  let u := Units.mk0 (g i j) he
  refine ⟨ϖ * u⁻¹, fun a b => ?_⟩
  rw [scalar_entry, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc]
  have hs : valuation F ((u : F)⁻¹ * g a b) ≤ 1 := by
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (Iwasawa.valuation_pos (valuation F) u), mul_one]
    exact hb a b
  have hl := val_mul_lt_one_left hϖ.1 hs
  exact ⟨hl.le, fun _ => hl⟩

/-- Left multiplication by the inverse rotation shifts the radical into the order. -/
theorem inv_mul_order (hϖ : IsUniformizingElement (valuation F) ϖ) {g : G}
    (hg : IsIwahoriRadical g.val) : IsIwahoriOrder ((kpAffineRotation m ϖ)⁻¹ * g).val := by
  intro i j
  obtain ⟨k, rfl⟩ := (finRotate (m+1)).surjective i
  rw [kpAffineRotation, mul_inv_rev, permutation_inv, inv_inv, mul_assoc,
    permutation_mul_entry, show (finRotate (m+1))⁻¹ (finRotate (m+1) k) = k from Equiv.symm_apply_apply _ _, ← map_inv, Units.val_mul,
    Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, Pi.inv_apply, Units.val_inv_eq_inv_val]
  by_cases hk : k = Fin.last m
  · rw [hk, finRotate_last]
    simp only [rotDiag, ↓reduceIte]
    refine ⟨val_inv_mul_le_one hϖ ((hg _ j).2 (Fin.le_last j)), ?_⟩
    exact fun h => (not_lt_of_ge (Fin.zero_le _) h).elim
  · simp only [rotDiag, ite_eq_right hk, Units.val_one, inv_one, one_mul]
    refine ⟨(hg k j).1, fun hj => (hg k j).2 ?_⟩
    rw [Fin.lt_def, finRotate_val_of_ne_last hk] at hj
    exact Nat.le_of_lt_succ hj

private theorem shift (hϖ : IsUniformizingElement (valuation F) ϖ) (g : G)
    (hg : IsIwahoriOrder g.val) :
    ∃ k : ℕ, let y := (kpAffineRotation m ϖ)⁻¹ ^ k * g
             IsIwahoriOrder y.val ∧ ∃ i, resOf (y i i) ≠ 0 := by
  let R := kpAffineRotation m ϖ
  by_contra h
  have hall (k : ℕ) : IsIwahoriOrder (R⁻¹ ^ k * g).val := by
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      apply inv_mul_order hϖ
      intro i j
      refine ⟨(ih i j).1, fun hji => ?_⟩
      rcases hji.eq_or_lt with he | hl
      · subst j
        exact (resOf_eq_zero_iff (ih i i).1).mp (Classical.byContradiction fun hn => h ⟨k, ih, i, hn⟩)
      · exact (ih i j).2 hl
  obtain ⟨b,hb⟩ := hϖ.2 (determinant g : F) (determinant g).ne_zero
  let k := b.toNat + 1
  have hv : valuation F (determinant (R⁻¹ ^ k * g) : F) ≤ 1 :=
    BaseChange.IwahoriSliceTrace.val_det_le_one (x := (R⁻¹ ^ k * g).val)
      (fun i j => (hall k i j).1)
  simp only [map_mul, map_pow, map_inv, R, det, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, Valuation.map_neg, map_one,
    one_pow, one_mul, map_inv₀, hb] at hv
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos (Iwasawa.valuation_pos (valuation F) ϖ) k), mul_one,
    ← zpow_natCast] at hv
  exact (not_lt_of_ge hv) (zpow_right_strictAnti₀ (Iwasawa.valuation_pos (valuation F) ϖ)
    hϖ.1 (show b < (k : ℤ) by dsimp [k]; omega))

end kpAffineRotation

/-- Scalar and inverse rotation multiples meet the Iwahori order outside its radical. -/
def KPAffineOrderReductionStatement : Prop :=
  ∀ {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} {ϖ : Fˣ},
    IsUniformizingElement (valuation F) ϖ → ∀ g : GeneralLinear (m+1) F,
    ∃ (z : Fˣ) (k : ℕ), let y := (kpAffineRotation m ϖ)⁻¹ ^ k * (scalar z * g)
                        IsIwahoriOrder y.val ∧ ∃ i, resOf (y i i) ≠ 0

theorem kpAffineOrderReduction : KPAffineOrderReductionStatement := by
  intro F _ _ m ϖ hϖ g
  obtain ⟨z, hz⟩ := kpAffineRotation.scale hϖ g
  exact ⟨z, kpAffineRotation.shift hϖ _ hz⟩

end Langlands.KazhdanPatterson

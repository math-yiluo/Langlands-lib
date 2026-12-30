import Langlands.Theta.WeilIndex.Invariants

/-! # Determinant and Hasse comparisons from the relative Weil index -/

noncomputable section
namespace Langlands.GroupScheme.KottwitzHilbert
open Theta HarmonicAnalysis LocalClassField QuadraticMap

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [NeZero (2 : L)]

private lemma square_ratio (A B : Lˣ) (he : ∀ t : Lˣ, hilbertSymbol L A t = hilbertSymbol L B t) :
    ∃ u : Lˣ, A = B * u ^ 2 := by
  have hs : IsSquare ((A / B : Lˣ) : L) := by
    by_contra h
    obtain ⟨t, ht⟩ := exists_hilbertSymbol_eq_neg_one (a := A / B) h
    have h₁ : hilbertSymbol L (A / B) t = 1 := by
      apply mul_right_cancel (b := hilbertSymbol L B t)
      rw [← hilbertSymbol_mul_left, div_mul_cancel, he, one_mul]
    exact (by decide : (-1 : ℤˣ) ≠ 1) (ht.symm.trans h₁)
  obtain ⟨u, hu⟩ := hs
  have hn : u ≠ 0 := by
    intro hz
    exact (A / B).ne_zero (by rw [hu, hz, zero_mul])
  refine ⟨Units.mk0 u hn, ?_⟩
  rw [mul_comm, ← div_eq_iff_eq_mul, pow_two]
  exact Units.ext hu

private lemma normalized_ne (A : Lˣ) (ψ : UnitaryAdditiveCharacter L) :
    normalizedWeilIndex A ψ ≠ 0 := by
  intro h
  have hn := norm_normalizedWeilIndex ψ A
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

private lemma compare_normalized (A B : Lˣ) (a b s : ℤˣ)
    (h : ∀ ψ : UnitaryAdditiveCharacter L,
      normalizedWeilIndex A ψ * ((a : ℤ) : ℂ) =
        ((s : ℤ) : ℂ) * (normalizedWeilIndex B ψ * ((b : ℤ) : ℂ))) :
    (∃ u : Lˣ, A = B * u ^ 2) ∧ s = a * b := by
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter L
  have hdet : ∃ u : Lˣ, A = B * u ^ 2 := by
    apply square_ratio
    intro t
    have hs := h (ψ.scale t)
    rw [normalizedWeilIndex_scale, normalizedWeilIndex_scale, mul_right_comm,
      mul_right_comm (normalizedWeilIndex B ψ), ← mul_assoc ((s : ℤ) : ℂ), ← h ψ] at hs
    have hn : normalizedWeilIndex A ψ * ((a : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero (normalized_ne A ψ) (Int.cast_ne_zero.mpr a.ne_zero)
    exact Units.ext (Int.cast_injective (mul_left_cancel₀ hn hs))
  refine ⟨hdet, ?_⟩
  obtain ⟨u, hu⟩ := hdet
  have he := h ψ
  rw [hu, normalizedWeilIndex_mul_sq, mul_left_comm ((s : ℤ) : ℂ), ← Int.cast_mul,
    ← Units.val_mul] at he
  have ha : a = s * b := Units.ext (Int.cast_injective (mul_left_cancel₀ (normalized_ne B ψ) he))
  rw [ha, mul_assoc, Int.units_mul_self, mul_one]

/-- If the relative Weil index for two diagonals of equal length is the same sign
for every character, the determinants agree modulo squares and the Hasse product
is that sign. -/
theorem compare_weil_diagonal {n : ℕ} (a b : Fin n → Lˣ) (s : ℤˣ)
    (h : ∀ ψ : UnitaryAdditiveCharacter L,
      weilIndex (fun x : Fin n → L => ψ.complex (∑ i, (a i : L) * x i ^ 2)) =
        ((s : ℤ) : ℂ) * weilIndex (fun x : Fin n → L => ψ.complex (∑ i, (b i : L) * x i ^ 2))) :
    (∃ u : Lˣ, (∏ i, a i) = (∏ i, b i) * u ^ 2) ∧
      s = diagonalHasseInvariant a * diagonalHasseInvariant b := by
  apply compare_normalized
  intro ψ
  have he := h ψ
  simp_rw [← weightedSumSquares_units_apply, weilIndex_weightedSumSquares] at he
  apply mul_right_cancel₀ (pow_ne_zero n (weilIndexOne_ne_zero ψ))
  rw [mul_right_comm, he, mul_right_comm (normalizedWeilIndex _ ψ), mul_assoc ((s : ℤ) : ℂ)]

end Langlands.GroupScheme.KottwitzHilbert

import Langlands.Representation.Jacquet.SlopeReduction

/-! # Regular slope chambers and block scalar translation -/

noncomputable section

namespace Langlands.Jacquet

open GeneralLinear JacquetLanglands ValuativeRel

variable {F E : Type*} [Field F] [Field E] [ValuativeRel E] {r : ℕ}
  (B : BlockShape r) (φ : F →+* E)

/-- The diagonal entries after multiplication by a tuple of block scalars. -/
def translatedDiagonal (a : Fin B.length → Fˣ) (d : Fin r → Eˣ) (i : Fin r) : Eˣ :=
  Units.map φ.toMonoidHom (a (B.coordinateBlock i)) * d i

/-- A Levi tuple with a specified diagonalization, distinct entries and strictly ordered
blocks of constant multiplicative valuation. -/
structure IsRegularSlopeChamber (y : B.Levi F) (s : B.Levi E) (d : Fin r → Eˣ) : Prop where
  diagonal : (B.leviEmbedding E s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F y) *
    B.leviEmbedding E s = Iwasawa.diagonalUnits d
  injective : Function.Injective (fun i => (d i : E))
  block : ∀ i j, B.coordinateBlock i = B.coordinateBlock j → valuation E (d i : E) = valuation E (d j : E)
  strict : ∀ i j, B.coordinateBlock i < B.coordinateBlock j → valuation E (d i : E) < valuation E (d j : E)

variable {B φ} {y : B.Levi F} {s : B.Levi E} {d : Fin r → Eˣ}

theorem IsRegularSlopeChamber.regular (h : IsRegularSlopeChamber B φ y s d) :
    IsRegularSemisimple (B.leviEmbedding F y) :=
  (isRegularSemisimple_iff_injective_of_conj φ _ _ d h.diagonal).mpr h.injective

/-- Translation retains the same diagonalizer. For regularity it suffices to check
separation between the new blocks. -/
theorem IsRegularSlopeChamber.translate (h : IsRegularSlopeChamber B φ y s d)
    (a : Fin B.length → Fˣ)
    (hlt : ∀ i j, B.coordinateBlock i < B.coordinateBlock j →
      valuation E (translatedDiagonal B φ a d i : E) < valuation E (translatedDiagonal B φ a d j : E)) :
    IsRegularSlopeChamber B φ (B.blockScalarLevi F a * y) s (translatedDiagonal B φ a d) := by
  refine ⟨?_, ?_, ?_, hlt⟩
  · let e (i : Fin B.length) (j : Fin (B.size i)) :=
      Units.map φ.toMonoidHom (a i) * d (B.indexEquiv ⟨i, j⟩)
    have he : (fun i => e (B.indexEquiv.symm i).1 (B.indexEquiv.symm i).2) =
        translatedDiagonal B φ a d := by
      funext i
      change _ * d (B.indexEquiv (B.indexEquiv.symm i)) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← he, ← leviEmbedding_diagonalUnits B e, map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul]
    apply congrArg (B.leviEmbedding E)
    funext i
    exact conj_scalar_mul_eq φ (y i) (s i) _ (conj_block_eq_diagonalUnits B φ y s d h.diagonal i) (a i)
  · intro i j hij
    have hb : B.coordinateBlock i = B.coordinateBlock j := by
      rcases lt_trichotomy (B.coordinateBlock i) (B.coordinateBlock j) with hl | he | hg
      · exact ((hlt i j hl).ne (congrArg (valuation E) hij)).elim
      · exact he
      · exact ((hlt j i hg).ne (congrArg (valuation E) hij.symm)).elim
    simp only [translatedDiagonal, hb, Units.val_mul] at hij
    exact h.injective (mul_left_cancel₀ (Units.ne_zero _) hij)
  · intro i j hij
    simp only [translatedDiagonal, hij, Units.val_mul, map_mul, h.block i j hij]

/-- Nondecreasing scalar valuations preserve strict separation between blocks. -/
theorem IsRegularSlopeChamber.translate_of_monotone [ValuativeRel F]
    (h : IsRegularSlopeChamber B φ y s d)
    (hφ : ∀ a b, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    (a : Fin B.length → Fˣ) (ha : Monotone fun i => valuation F (a i : F)) :
    IsRegularSlopeChamber B φ (B.blockScalarLevi F a * y) s (translatedDiagonal B φ a d) := by
  apply h.translate
  intro i j hij
  simp only [translatedDiagonal, Units.val_mul, map_mul]
  have hle := (valuation_map_le_iff φ hφ _ _).mpr (ha hij.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle zero_le) (mul_lt_mul_of_pos_left (h.strict i j hij)
    (Iwasawa.valuation_pos (valuation E) (Units.map φ.toMonoidHom (a (B.coordinateBlock j)))))

end Langlands.Jacquet

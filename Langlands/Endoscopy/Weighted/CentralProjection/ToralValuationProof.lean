import Langlands.Endoscopy.Weighted.CentralProjection.ToralValuation

/-! # Strict positivity through a prime-to-characteristic cokernel -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open ValuativeRel

universe u v

private theorem positive_iff {E : Type u} [Field E] [ValuativeRel E] {p : ℕ}
    (hu : ∀ n : ℕ, ¬ p ∣ n → valuation E (n : E) = 1)
    {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (hf : UnitCokernel p f) (y : Y →+ E) : Positive (y.comp f) ↔ Positive y := by
  obtain ⟨n, hn, hlift⟩ := hf
  refine ⟨fun h χ => ?_, fun h χ => h (f χ)⟩
  obtain ⟨ψ, hψ⟩ := hlift χ
  have h' := h ψ
  rw [AddMonoidHom.comp_apply, hψ, map_nsmul, nsmul_eq_mul, map_mul, hu n hn, one_mul] at h'
  exact h'

/-- Strict positivity in character coordinates, including both factors of a product. -/
theorem toralValuation : ToralValuationStatement.{u,v} := by
  intro E _ _ p _
  have hu (n : ℕ) (hn : ¬ p ∣ n) : valuation E (n : E) = 1 := by
    let O := (valuation E).integer
    have h : IsLocalRing.residue O (n : O) ≠ 0 := by
      rw [map_natCast]
      exact fun he => hn ((CharP.cast_eq_zero_iff _ p n).mp he)
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h
    have := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation E))).mp hunit
    simpa [O] using this
  refine ⟨hu, fun {_ _} _ _ f => ⟨fun h => ⟨_, h, f.range.nsmul_index_mem⟩,
    positive_iff hu f⟩, ?_⟩
  intro X Z D _ _ _ f hf x z d hx
  have he : x = (z.coprod d).comp f := by ext χ; exact hx χ
  rw [he, positive_iff hu f hf]
  constructor
  · intro h
    exact ⟨fun χ => by simpa using h (χ, 0), fun χ => by simpa using h (0, χ)⟩
  · rintro ⟨hz, hd⟩ ⟨χ, ψ⟩
    exact lt_of_le_of_lt ((valuation E).map_add _ _) (max_lt (hz χ) (hd ψ))

end Langlands.Endoscopy.Weighted.CentralProjection

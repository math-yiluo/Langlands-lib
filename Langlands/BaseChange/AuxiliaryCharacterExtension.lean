import Langlands.BaseChange.AuxiliaryCharacterGluing
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity

/-!
# Extending characters agreeing on an intersection

Characters of two subgroups `B` and `N` of a commutative group `A` which agree on `B ∩ N`
extend to a common character of `A` with values in the circle. This is used to prescribe the
central character of the inducing character on `GL_m(E)` in the auxiliary construction of
Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed pp. 185–186).
-/

noncomputable section

namespace Langlands.BaseChange.CharacterGluing

/-- **Common extension.** -/
theorem exists_extension_of_agree {A : Type*} [CommGroup A] (B N : Subgroup A)
    (θ : B →* Circle) (χ : N →* Circle)
    (h : ∀ (x : A) (hB : x ∈ B) (hN : x ∈ N), θ ⟨x, hB⟩ = χ ⟨x, hN⟩) :
    ∃ Λ : A →* Circle, (∀ x : B, Λ x = θ x) ∧ ∀ x : N, Λ x = χ x := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_char_of_mul (B ⊔ N) B N le_sup_left le_sup_right
    (fun j hj => by
      obtain ⟨b, hb, n, hn, rfl⟩ := Subgroup.mem_sup.1 hj
      exact ⟨b, hb, n, hn, rfl⟩)
    (fun b _ n hn => by rwa [mul_comm b⁻¹, inv_mul_cancel_right])
    θ χ h
    (fun b _ n hn => by
      congr 1
      apply Subtype.ext
      change b⁻¹ * n * b = n
      rw [mul_comm b⁻¹, inv_mul_cancel_right])
  obtain ⟨Λ, hΛ⟩ := Plancherel.exists_circle_character_extension (B ⊔ N).subtype
    Subtype.val_injective Λ₀
  refine ⟨Λ, fun x => ?_, fun x => ?_⟩
  · have h1 := hΛ₀ x x.2 1 N.one_mem
    have h2 : Λ x = Λ₀ ⟨x * 1, (B ⊔ N).mul_mem (le_sup_left (α := Subgroup A) x.2)
        (le_sup_right (α := Subgroup A) N.one_mem)⟩ := by
      rw [← hΛ]
      change Λ x = Λ (x * 1)
      rw [mul_one]
    rw [h2, h1, show (⟨1, N.one_mem⟩ : N) = 1 from rfl, map_one, mul_one]
  · have h1 := hΛ₀ 1 B.one_mem x x.2
    have h2 : Λ x = Λ₀ ⟨1 * x, (B ⊔ N).mul_mem (le_sup_left (α := Subgroup A) B.one_mem)
        (le_sup_right (α := Subgroup A) x.2)⟩ := by
      rw [← hΛ]
      change Λ x = Λ (1 * x)
      rw [one_mul]
    rw [h2, h1, show (⟨1, B.one_mem⟩ : B) = 1 from rfl, map_one, one_mul]

end Langlands.BaseChange.CharacterGluing

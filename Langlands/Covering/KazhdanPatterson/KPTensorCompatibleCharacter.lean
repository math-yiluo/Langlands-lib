import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCentralCharacter
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.RankinSelberg.HighlyRamified.InducedLevel

/-! # Extending the scalar character of a subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

section ScalarRestriction

variable {C G V : Type*} [CommGroup C] [Group G] [AddCommGroup V] [Module ℂ V]
  [Nontrivial V] (f : C →* G) (N : Subgroup G) (ρ : Representation ℂ N V)

/-- Scalar action where an abelian group maps into `N` is the restriction
of a complex character of the abelian group. -/
theorem exists_character_of_scalar_restriction
    (h : ∀ (z : C) (hz : f z ∈ N), ∃ a : ℂ, ∀ v, ρ ⟨f z, hz⟩ v = a • v) :
    ∃ ω : C →* ℂˣ, ∀ (z : C) (hz : f z ∈ N) (v : V),
      ρ ⟨f z, hz⟩ v = (ω z : ℂ) • v := by
  let N₀ := N.comap f
  let p : N₀ →* N :=
    { toFun := fun z => ⟨f z.val, z.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a.val b.val) }
  choose b hb using fun z : N₀ => h z.val z.property
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hb₀ (z : N₀) : b z ≠ 0 := by
    intro hzero
    have hact : ρ (p z) v = 0 := by
      change ρ ⟨f z.val, z.property⟩ v = 0
      rw [hb z, hzero, zero_smul]
    have hkill : ρ ((p z)⁻¹ * p z) v = 0 := by
      rw [map_mul, Module.End.mul_apply, hact, map_zero]
    rw [inv_mul_cancel, map_one, Module.End.one_apply] at hkill
    exact hv hkill
  let χ : N₀ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (b z) (hb₀ z)
      map_one' := by
        apply Units.ext
        change b 1 = 1
        have h₁ : ρ (p 1) v = b 1 • v := hb 1 v
        rw [map_one, map_one, Module.End.one_apply] at h₁
        exact smul_left_injective ℂ hv (h₁.symm.trans (one_smul ℂ v).symm)
      map_mul' := fun z w => by
        apply Units.ext
        change b (z * w) = b z * b w
        have hm : ρ (p (z * w)) v = b (z * w) • v := hb (z * w) v
        rw [map_mul, map_mul, Module.End.mul_apply, show ρ (p w) v = b w • v from hb w v,
          map_smul, show ρ (p z) v = b z • v from hb z v, smul_smul] at hm
        exact (smul_left_injective ℂ hv hm).symm.trans (mul_comm _ _) }
  have hcomm (a b : C) : a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup C) := by
    simp [mul_assoc]
  obtain ⟨ω, hω, _⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ)
    (⊥ : Subgroup C) N₀ hcomm χ (fun z hz => by
      have he : z = 1 := Subtype.ext (Subgroup.mem_bot.mp hz)
      rw [he, map_one])
  refine ⟨ω, fun z hz w => ?_⟩
  let z₀ : N₀ := ⟨z, hz⟩
  have he : ω z = χ z₀ := hω z₀
  rw [he]
  exact hb z₀ w

end ScalarRestriction

end Langlands.KazhdanPatterson

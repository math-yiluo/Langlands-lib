import Langlands.Endoscopy.Weighted.CoverCompactProduct

/-! # Cancellation of a finite kernel and cokernel in a commuting square -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Weighted.CentralProjection

variable {G H K : Type*} [Group G] [Group H] [Group K]

theorem card_ker_comp (f : G →* H) (g : H →* K) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card (f.range ⊓ g.ker : Subgroup H) := by
  have hl : f.ker ≤ (g.comp f).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  have he : (g.comp f).ker.map f = f.range ⊓ g.ker := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩, hx⟩
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,hx,rfl⟩
  have h := projected_index_factor f (show ⊥ ≤ (g.comp f).ker from bot_le)
  rw [inf_eq_left.mpr hl, he, Subgroup.map_bot, Subgroup.relIndex_bot_left,
    Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h
  exact h

theorem index_range_factor (f : G →* H) (g : H →* K) :
    f.range.index = f.range.relIndex g.ker * (g.comp f).range.relIndex g.range := by
  have h := projected_index_factor g (show f.range ≤ ⊤ from le_top)
  rwa [Subgroup.relIndex_top_right, inf_top_eq, MonoidHom.map_range, Subgroup.map_top] at h

/-- One finite middle index suffices even when the other indices use the
zero convention for infinite cardinalities. -/
theorem kernelIndexRatio_comp (f : G →* H) (g : H →* K)
    (h : f.range.index ≠ 0 ∨ Nat.card g.ker ≠ 0) :
    kernelIndexRatio (g.comp f) = kernelIndexRatio f * kernelIndexRatio g := by
  have he := index_range_factor f g
  have hk := Subgroup.relIndex_mul_card f.range g.ker
  have hn : (f.range.relIndex g.ker : ℝ≥0) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rcases h with h | h
    · exact left_ne_zero_of_mul (he ▸ h)
    · exact left_ne_zero_of_mul (hk.symm ▸ h)
  have hi : (g.comp f).range.relIndex g.range * g.range.index = (g.comp f).range.index :=
    Subgroup.relIndex_mul_index (by rw [← MonoidHom.map_range]; exact Subgroup.map_le_range _ _)
  rw [kernelIndexRatio, kernelIndexRatio, kernelIndexRatio, card_ker_comp, he, ← hk, ← hi,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm,
    mul_left_comm (Nat.card f.ker : ℝ≥0), mul_assoc (f.range.relIndex g.ker : ℝ≥0),
    mul_div_mul_left _ _ hn]

/-- A map with finite kernel and image of finite index intertwining two
endomorphisms identifies their kernel-to-index ratios. -/
theorem kernelIndexRatio_square (f : G →* H) (s : G →* G) (t : H →* H)
    (hf : Finite f.ker) (hi : f.range.index ≠ 0) (he : f.comp s = t.comp f) :
    kernelIndexRatio s = kernelIndexRatio t := by
  have h := congrArg kernelIndexRatio he
  rw [kernelIndexRatio_comp s f (Or.inr Nat.card_pos.ne'),
    kernelIndexRatio_comp f t (Or.inl hi), mul_comm (kernelIndexRatio f),
    mul_left_inj' (kernelIndexRatio_pos f hf hi).ne'] at h
  exact h

section Linear
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Kernel order over cokernel order for a homomorphism of integral modules. -/
def linearRatio (f : X →ₗ[ℤ] Y) : ℝ≥0 :=
  (Nat.card (LinearMap.ker f) : ℝ≥0) / (Nat.card (Y ⧸ LinearMap.range f) : ℝ≥0)

theorem linearRatio_prod (s : Module.End ℤ X) (t : Module.End ℤ Y) :
    linearRatio (s.prodMap t) = linearRatio s * linearRatio t := by
  have he : Nat.card ((X × Y) ⧸ (LinearMap.range s).prod (LinearMap.range t)) =
      Nat.card (X ⧸ LinearMap.range s) * Nat.card (Y ⧸ LinearMap.range t) :=
    AddSubgroup.index_prod (LinearMap.range s).toAddSubgroup (LinearMap.range t).toAddSubgroup
  have hk : Nat.card ((LinearMap.ker s).prod (LinearMap.ker t)) =
      Nat.card (LinearMap.ker s) * Nat.card (LinearMap.ker t) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (AddSubgroup.prodEquiv (LinearMap.ker s).toAddSubgroup
      (LinearMap.ker t).toAddSubgroup).toEquiv
  rw [linearRatio, LinearMap.ker_prodMap, LinearMap.range_prodMap, he, hk,
    Nat.cast_mul, Nat.cast_mul, linearRatio, linearRatio, div_mul_div_comm]

theorem linearRatio_square (f : X →ₗ[ℤ] Y) (s : Module.End ℤ X) (t : Module.End ℤ Y)
    (hf : Finite (LinearMap.ker f)) (hi : Finite (Y ⧸ LinearMap.range f))
    (he : ∀ x, f (s x) = t (f x)) : linearRatio s = linearRatio t := by
  have hn : Nat.card (Y ⧸ LinearMap.range f) ≠ 0 := Nat.card_pos.ne'
  exact kernelIndexRatio_square (AddMonoidHom.toMultiplicative f.toAddMonoidHom)
    (AddMonoidHom.toMultiplicative s.toAddMonoidHom)
    (AddMonoidHom.toMultiplicative t.toAddMonoidHom)
    hf hn (MonoidHom.ext fun x => congrArg Multiplicative.ofAdd (he x.toAdd))

end Linear

end Langlands.Endoscopy.Weighted.CentralProjection

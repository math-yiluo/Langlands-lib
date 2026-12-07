import Langlands.GroupTheory.CocycleExtension
import Mathlib.GroupTheory.GroupExtension.Defs

/-! # A short five lemma for extensions built from two-cocycles

Let `c` be a normalized two-cocycle of `G` with values in `A`, and let `S` be a group extension
`1 → A → E → H → 1`. A homomorphism `f : c.Extension →* E` which is the identity on `A`
(`f (inl c a) = S.inl a`) and lies over a bijective homomorphism `φ : G →* H`
(`S.rightHom (f x) = φ (projection c x)`) is bijective, and hence a group isomorphism.
-/

namespace Langlands.NormalizedTwoCocycle.Extension

universe u v w x

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]
  {c : NormalizedTwoCocycle G A} {E : Type w} {H : Type x} [Group E] [Group H]

/-- **Short five lemma.** A homomorphism from the extension of a normalized two-cocycle `c` of
`G` with values in `A` to a group extension `S` of `H` by `A`, which is the identity on `A` and
lies over a bijective homomorphism `φ : G →* H`, is bijective. -/
theorem bijective_of_groupExtension (S : GroupExtension A E H) {φ : G →* H}
    (hφ : Function.Bijective φ) (f : c.Extension →* E)
    (hproj : ∀ x, S.rightHom (f x) = φ (projection c x))
    (hinl : ∀ a, f (inl c a) = S.inl a) : Function.Bijective f := by
  constructor
  · refine (injective_iff_map_eq_one f).2 fun x hx => ?_
    have hx' : projection c x = 1 := by
      apply hφ.1
      rw [← hproj, hx, map_one, map_one]
    have hmem : x ∈ (projection c).ker := hx'
    rw [← range_inl_eq_ker_projection] at hmem
    obtain ⟨a, rfl⟩ := hmem
    have ha : S.inl a = S.inl 1 := by rw [← hinl, hx, map_one]
    rw [S.inl_injective ha, map_one]
  · intro y
    obtain ⟨g, hg⟩ := hφ.2 (S.rightHom y)
    have hmem : (f (sectionMap c g))⁻¹ * y ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hproj, projection_sectionMap, hg, inv_mul_cancel]
    rw [← S.range_inl_eq_ker_rightHom] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨sectionMap c g * inl c a, ?_⟩
    rw [map_mul, hinl, ha, mul_inv_cancel_left]

/-- The group isomorphism given by the short five lemma
`NormalizedTwoCocycle.Extension.bijective_of_groupExtension`. -/
noncomputable def mulEquivOfGroupExtension (S : GroupExtension A E H) {φ : G →* H}
    (hφ : Function.Bijective φ) (f : c.Extension →* E)
    (hproj : ∀ x, S.rightHom (f x) = φ (projection c x))
    (hinl : ∀ a, f (inl c a) = S.inl a) : c.Extension ≃* E :=
  MulEquiv.ofBijective f (bijective_of_groupExtension S hφ f hproj hinl)

@[simp] theorem mulEquivOfGroupExtension_apply (S : GroupExtension A E H) {φ : G →* H}
    (hφ : Function.Bijective φ) (f : c.Extension →* E)
    (hproj : ∀ x, S.rightHom (f x) = φ (projection c x))
    (hinl : ∀ a, f (inl c a) = S.inl a) (x : c.Extension) :
    mulEquivOfGroupExtension S hφ f hproj hinl x = f x :=
  rfl

end Langlands.NormalizedTwoCocycle.Extension

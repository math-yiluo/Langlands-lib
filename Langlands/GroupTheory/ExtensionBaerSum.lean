import Langlands.GroupTheory.ExtensionPullback
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Baer sum of central group extensions -/

namespace Langlands.GroupTheory

open scoped IsMulCommutative

variable {A E₁ E₂ B : Type*} [Group A] [Group E₁] [Group E₂] [Group B]
variable (S₁ : GroupExtension A E₁ B) (S₂ : GroupExtension A E₂ B)
  (h₁ : S₁.inl.range ≤ Subgroup.center E₁) (h₂ : S₂.inl.range ≤ Subgroup.center E₂)

/-- The anti-diagonal subgroup of pairs `(S₁.inl a, (S₂.inl a)⁻¹)`. -/
def baerSumRelation : Subgroup (Pullback S₁.rightHom S₂.rightHom) :=
  let i₁ := S₁.inl.codRestrict (Subgroup.center E₁) (fun a => h₁ ⟨a, rfl⟩)
  let i₂ := S₂.inl.codRestrict (Subgroup.center E₂) (fun a => h₂ ⟨a, rfl⟩)
  (pullbackLift S₁.rightHom S₂.rightHom ((Subgroup.center E₁).subtype.comp i₁)
    ((Subgroup.center E₂).subtype.comp (invMonoidHom.comp i₂)) (by
      ext a
      change S₁.rightHom (S₁.inl a) = S₂.rightHom ((S₂.inl a)⁻¹)
      simp)).range

theorem mem_baerSumRelation (z : Pullback S₁.rightHom S₂.rightHom) :
    z ∈ baerSumRelation S₁ S₂ h₁ h₂ ↔ ∃ a : A, (S₁.inl a, (S₂.inl a)⁻¹) = z.val := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

theorem baerSumRelation_le_center :
    baerSumRelation S₁ S₂ h₁ h₂ ≤ Subgroup.center (Pullback S₁.rightHom S₂.rightHom) := by
  intro z hz
  obtain ⟨a, ha⟩ := (mem_baerSumRelation S₁ S₂ h₁ h₂ z).mp hz
  apply Subgroup.comap_center_le_center
    (f := (pullbackSubgroup S₁.rightHom S₂.rightHom).subtype) Subtype.val_injective
  change z.val ∈ Subgroup.center (E₁ × E₂)
  rw [← ha, Subgroup.center_prod]
  exact ⟨h₁ ⟨a, rfl⟩, (Subgroup.center E₂).inv_mem (h₂ ⟨a, rfl⟩)⟩

instance baerSumRelation_normal : (baerSumRelation S₁ S₂ h₁ h₂).Normal :=
  Subgroup.normal_of_le_center (baerSumRelation_le_center S₁ S₂ h₁ h₂)

/-- The fiber product over the common base, divided by the central anti-diagonal. -/
abbrev BaerSum := Pullback S₁.rightHom S₂.rightHom ⧸ baerSumRelation S₁ S₂ h₁ h₂

/-- The quotient homomorphism on pairs with equal image in the base. -/
def baerSumQuotient : Pullback S₁.rightHom S₂.rightHom →* BaerSum S₁ S₂ h₁ h₂ :=
  QuotientGroup.mk' _

/-- The map induced by the kernel embedding in the first factor. -/
def baerSumInl : A →* BaerSum S₁ S₂ h₁ h₂ :=
  (baerSumQuotient S₁ S₂ h₁ h₂).comp (pullbackExtension S₁ S₂.rightHom).inl

/-- The kernel embedding `a ↦ (1, S₂.inl a)` in the second factor of the fiber product. -/
def baerSumPairInr : A →* Pullback S₁.rightHom S₂.rightHom :=
  pullbackLift S₁.rightHom S₂.rightHom 1 S₂.inl (by simp)

/-- Both kernel embeddings induce the same homomorphism into the quotient. -/
theorem baerSum_agree :
    baerSumInl S₁ S₂ h₁ h₂ = (baerSumQuotient S₁ S₂ h₁ h₂).comp (baerSumPairInr S₁ S₂) := by
  apply MonoidHom.ext
  intro a
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_baerSumRelation S₁ S₂ h₁ h₂ _).mpr
  refine ⟨a, ?_⟩
  change (S₁.inl a, (S₂.inl a)⁻¹) = (S₁.inl a / 1, 1 / S₂.inl a)
  simp

/-- The projection induced by either of the maps from the fiber product to the common base. -/
def baerSumProjection : BaerSum S₁ S₂ h₁ h₂ →* B :=
  QuotientGroup.lift _ (S₁.rightHom.comp (pullbackFst S₁.rightHom S₂.rightHom)) (by
    intro z hz
    obtain ⟨a, ha⟩ := (mem_baerSumRelation S₁ S₂ h₁ h₂ z).mp hz
    change S₁.rightHom z.val.1 = 1
    rw [← ha]
    exact S₁.rightHom_inl a)

@[simp] theorem baerSumProjection_quotient (z : Pullback S₁.rightHom S₂.rightHom) :
    baerSumProjection S₁ S₂ h₁ h₂ (baerSumQuotient S₁ S₂ h₁ h₂ z) =
      S₁.rightHom z.val.1 := rfl

theorem baerSumProjection_quotient_snd (z : Pullback S₁.rightHom S₂.rightHom) :
    baerSumProjection S₁ S₂ h₁ h₂ (baerSumQuotient S₁ S₂ h₁ h₂ z) =
      S₂.rightHom z.val.2 := z.property

/-- The Baer sum gives an extension of the common base by the common kernel. -/
def baerSumExtension : GroupExtension A (BaerSum S₁ S₂ h₁ h₂) B where
  inl := baerSumInl S₁ S₂ h₁ h₂
  rightHom := baerSumProjection S₁ S₂ h₁ h₂
  inl_injective := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    have hrel : (pullbackExtension S₁ S₂.rightHom).inl a ∈ baerSumRelation S₁ S₂ h₁ h₂ :=
      (QuotientGroup.eq_one_iff _).mp ha
    obtain ⟨b, hb⟩ := (mem_baerSumRelation S₁ S₂ h₁ h₂ _).mp hrel
    have hb₂ : (S₂.inl b)⁻¹ = 1 := congrArg Prod.snd hb
    have hb₁ : b = 1 :=
      (map_eq_one_iff S₂.inl S₂.inl_injective).mp (inv_eq_one.mp hb₂)
    have ha₁ : S₁.inl b = S₁.inl a := congrArg Prod.fst hb
    exact (S₁.inl_injective ha₁).symm.trans hb₁
  range_inl_eq_ker_rightHom := by
    apply Subgroup.ext
    intro y
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      exact S₁.rightHom_inl a
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (baerSumRelation S₁ S₂ h₁ h₂) y
      intro hz
      have hz₁ : S₁.rightHom z.val.1 = 1 := hz
      have hz₂ : S₂.rightHom z.val.2 = 1 := z.property.symm.trans hz₁
      obtain ⟨a, ha⟩ : z.val.1 ∈ S₁.inl.range := by
        rwa [S₁.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      obtain ⟨b, hb⟩ : z.val.2 ∈ S₂.inl.range := by
        rwa [S₂.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      have hpair : (pullbackExtension S₁ S₂.rightHom).inl a * baerSumPairInr S₁ S₂ b = z := by
        apply Subtype.ext
        change (S₁.inl a * 1, 1 * S₂.inl b) = z.val
        simpa using Prod.ext ha hb
      have hagree := DFunLike.congr_fun (baerSum_agree S₁ S₂ h₁ h₂) b
      refine ⟨a * b, ?_⟩
      change baerSumInl S₁ S₂ h₁ h₂ (a * b) = baerSumQuotient S₁ S₂ h₁ h₂ z
      rw [map_mul, hagree]
      change baerSumQuotient S₁ S₂ h₁ h₂ ((pullbackExtension S₁ S₂.rightHom).inl a) *
        baerSumQuotient S₁ S₂ h₁ h₂ (baerSumPairInr S₁ S₂ b) = _
      rw [← map_mul, hpair]
  rightHom_surjective := by
    intro b
    obtain ⟨e₁, he₁⟩ := S₁.rightHom_surjective b
    obtain ⟨e₂, he₂⟩ := S₂.rightHom_surjective b
    exact ⟨baerSumQuotient S₁ S₂ h₁ h₂ ⟨(e₁, e₂), he₁.trans he₂.symm⟩, he₁⟩

/-- The kernel of the Baer sum is central. -/
theorem baerSumExtension_central :
    (baerSumExtension S₁ S₂ h₁ h₂).inl.range ≤ Subgroup.center (BaerSum S₁ S₂ h₁ h₂) := by
  rintro _ ⟨a, rfl⟩
  exact Subgroup.map_center_le_center (f := baerSumQuotient S₁ S₂ h₁ h₂)
    (QuotientGroup.mk'_surjective _) ⟨_, pullbackExtension_central S₁ S₂.rightHom h₁ ⟨a, rfl⟩, rfl⟩

end Langlands.GroupTheory

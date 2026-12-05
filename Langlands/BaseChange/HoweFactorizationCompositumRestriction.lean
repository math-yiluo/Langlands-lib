import Mathlib.FieldTheory.Galois.Infinite

/-! # Galois restriction in a Howe factorization compositum -/

noncomputable section

namespace Langlands.BaseChange

open IntermediateField

universe u v

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]

private local instance (E D : IntermediateField F K) : Algebra E ↥(E ⊔ D) :=
  (inclusion le_sup_left).toAlgebra

private local instance (E D : IntermediateField F K) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F K) : IsScalarTower F E ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F K) : IsScalarTower F D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (E D : IntermediateField F K) [IsGalois F E]

omit [IsGalois F E] in
private theorem restrict_sup_eq_top :
    E.restrict le_sup_left ⊔ D.restrict le_sup_right =
      (⊤ : IntermediateField F ↥(E ⊔ D)) := by
  rw [← lift_inj, lift_sup, lift_top, lift_restrict, lift_restrict]

/-- The compositum is Galois over the scale field. -/
theorem howeCompositum_isGalois [FiniteDimensional F E] : IsGalois D ↥(E ⊔ D) := by
  let e := E.restrict (le_sup_left : E ≤ E ⊔ D)
  let d := D.restrict (le_sup_right : D ≤ E ⊔ D)
  let l := restrictAlgEquiv (le_sup_left : E ≤ E ⊔ D)
  let r := restrictAlgEquiv (le_sup_right : D ≤ E ⊔ D)
  let : FiniteDimensional F e := l.toLinearEquiv.finiteDimensional
  let : IsGalois F e := IsGalois.of_algEquiv l
  let : IsGalois d ↥(E ⊔ D) := IsGalois.sup_right e d (restrict_sup_eq_top E D)
  exact IsGalois.of_equiv_equiv (f := r.symm.toRingEquiv) (g := RingEquiv.refl _) (by
    apply RingHom.ext
    intro x
    change (inclusion le_sup_right (r.symm x) : ↥(E ⊔ D)) = (x : ↥(E ⊔ D))
    exact congrArg Subtype.val (r.apply_symm_apply x))

/-- Restriction of an automorphism of the compositum over `D` to the normal
field `E` over `F`. -/
def howeCompositumRestriction : Gal(↥(E ⊔ D)/D) →* Gal(E/F) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom F)

theorem howeCompositumRestriction_commutes (τ : Gal(↥(E ⊔ D)/D)) (x : E) :
    inclusion le_sup_left (howeCompositumRestriction E D τ x) =
      (τ (inclusion le_sup_left x) : ↥(E ⊔ D)) :=
  AlgEquiv.restrictNormal_commutes (τ.restrictScalars F) E x

private theorem restriction_injective : Function.Injective (howeCompositumRestriction E D) := by
  apply (injective_iff_map_eq_one _).mpr
  intro τ hτ
  have hE : τ.restrictScalars F ∈ (E.restrict (le_sup_left : E ≤ E ⊔ D)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    change τ (inclusion le_sup_left x) = inclusion le_sup_left x
    rw [← howeCompositumRestriction_commutes E D τ, hτ]
    rfl
  have hD : τ.restrictScalars F ∈ (D.restrict (le_sup_right : D ≤ E ⊔ D)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    exact τ.commutes x
  have h := (show τ.restrictScalars F ∈
      (E.restrict (le_sup_left : E ≤ E ⊔ D)).fixingSubgroup ⊓
        (D.restrict (le_sup_right : D ≤ E ⊔ D)).fixingSubgroup from ⟨hE, hD⟩)
  rw [← fixingSubgroup_sup, restrict_sup_eq_top E D, fixingSubgroup_top] at h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun (Subgroup.mem_bot.mp h) x

private theorem mem_fixedField_range_iff [FiniteDimensional F E] (x : E) :
    x ∈ fixedField (howeCompositumRestriction E D).range ↔ (x : K) ∈ D := by
  let : IsGalois D ↥(E ⊔ D) := howeCompositum_isGalois E D
  constructor
  · intro hx
    have hfix : ∀ τ : Gal(↥(E ⊔ D)/D), τ (inclusion le_sup_left x) =
        inclusion le_sup_left x := by
      intro τ
      rw [← howeCompositumRestriction_commutes E D τ,
        (mem_fixedField_iff _ x).mp hx _ ⟨τ, rfl⟩]
    obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    have heq : (z : K) = (x : K) := congrArg Subtype.val hz
    exact heq ▸ z.property
  · intro hx
    rw [mem_fixedField_iff]
    intro σ hσ
    obtain ⟨τ, rfl⟩ := hσ
    apply (inclusion (le_sup_left : E ≤ E ⊔ D)).injective
    change inclusion le_sup_left (howeCompositumRestriction E D τ x) =
      inclusion le_sup_left x
    rw [howeCompositumRestriction_commutes E D]
    exact τ.commutes (⟨(x : K), hx⟩ : D)

/-- Restriction identifies the compositum Galois group with the subgroup of
`Gal(E/F)` fixing every point of the intersection with `D`. -/
def HoweFactorizationCompositumRestrictionStatement : Prop :=
  ∀ (F : Type u) [Field F] (K : Type v) [Field K] [Algebra F K]
    (E D : IntermediateField F K) [IsGalois F E] [FiniteDimensional F E],
    Function.Injective (howeCompositumRestriction E D) ∧
      ∀ σ : Gal(E/F), σ ∈ (howeCompositumRestriction E D).range ↔
        ∀ x : E, (x : K) ∈ D → σ x = x

/-- Proof of `HoweFactorizationCompositumRestrictionStatement`. -/
theorem howeFactorizationCompositumRestriction :
    HoweFactorizationCompositumRestrictionStatement.{u, v} := by
  intro F _ K _ _ E D _ _
  refine ⟨restriction_injective E D, fun σ => ?_⟩
  rw [← fixingSubgroup_fixedField (howeCompositumRestriction E D).range,
    IntermediateField.mem_fixingSubgroup_iff]
  exact forall_congr' fun x => imp_congr_left (mem_fixedField_range_iff E D x)

end Langlands.BaseChange

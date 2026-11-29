import Langlands.Geometry.Analytic.SemilinearInducedSpace

/-! # Extension across the semilinear induction unit -/

noncomputable section

open CategoryTheory Opposite

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open PresentedAffinoidAlgebra.InducedAction (correction correction_spec)
open SaturatedAtlasPresentation.InducedSpace (baseCoset baseRep)

set_option backward.isDefEq.respectTransparency false

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G] (H : Subgroup G)
  (X : K.CompatibleAnalyticCategory.{u, max z v}) (χ : G →* Aut (op K))
  (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)
  {Y : SpaceOverField.{u, max z v}} (σ : G →* Aut Y)
  (f : withField.{u, max z v} K X ⟶ Y)
  (hf : ∀ g : G, (χ g).asIso.hom ≫ fieldProjection.{u, max z v}.map f =
    fieldProjection.{u, max z v}.map f ≫ fieldProjection.{u, max z v}.map (σ g).asIso.hom)

/-- The extension map on one twisted copy. -/
def extensionLeg (c : G ⧸ H) : withField.{u, max z v} K (twistedCopies H X χ c) ⟶ Y :=
  (twist H X χ c).inv ≫ f ≫ (σ c.out).asIso.hom

include hf in
private theorem fieldMap_extensionLeg (c : G ⧸ H) :
    fieldMap.{u, max z v} (extensionLeg H X χ σ f c) = fieldMap.{u, max z v} f := by
  have he : fieldProjection.{u, max z v}.map (extensionLeg H X χ σ f c) =
      fieldProjection.{u, max z v}.map f := by
    rw [extensionLeg, Functor.map_comp, Functor.map_comp, projection_twist_inv]
    change (χ c.out⁻¹).asIso.hom ≫
      (fieldProjection.{u, max z v}.map f : op K ⟶ Y.base) ≫
      fieldProjection.{u, max z v}.map (σ c.out).asIso.hom = _
    rw [← hf, autHom_comp_assoc, ← map_mul, mul_inv_cancel, map_one]
    exact Category.id_comp _
  exact congrArg Quiver.Hom.unop he

/-- Extend an arrow whose coefficient embedding intertwines all the
specified operators of the larger group. -/
def extension : space H X χ ⟶ Y :=
  fixedFieldUnionDesc.{u, v, z} (twistedCopies H X χ) (fieldMap.{u, max z v} f)
    (extensionLeg H X χ σ f) (fieldMap_extensionLeg H X χ σ f hf)

@[simp]
theorem fieldMap_extension :
    fieldMap.{u, max z v} (extension H X χ σ f hf) = fieldMap.{u, max z v} f :=
  fieldMap_fixedFieldUnionDesc.{u, v, z} _ _ _ _

@[reassoc (attr := simp)]
theorem copy_extension (c : G ⧸ H) :
    copy H X χ c ≫ extension H X χ σ f hf = extensionLeg H X χ σ f c :=
  fixedFieldUnionInclusion_desc.{u, v, z} _ _ _ _ _

variable (hEquiv : ∀ h : H, (ρ h).asIso.hom ≫ f = f ≫ (σ (h : G)).asIso.hom)

include hEquiv in
theorem actionMap_extension (g : G) :
    actionMap H X χ ρ hχ g ≫ extension H X χ σ f hf =
      extension H X χ σ f hf ≫ (σ g).asIso.hom := by
  apply fixedFieldUnion_hom_ext.{u, v, z} (twistedCopies H X χ)
    (fieldMap.{u, max z v} f ≫ (χ g).asIso.hom.unop)
  · rw [fieldMap_comp, fieldMap_extension, fieldMap_actionMap]
  · rw [fieldMap_comp, fieldMap_extension]
    exact (congrArg Quiver.Hom.unop (hf g)).symm
  · intro c
    rw [copy_actionMap_assoc, copy_extension_assoc, actionLeg, extensionLeg]
    simp only [Category.assoc, copy_extension, extensionLeg, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((ρ (correction H g c)).asIso.hom) f, hEquiv, Category.assoc,
      autHom_comp, autHom_comp, ← map_mul, ← map_mul, ← correction_spec]

include hEquiv in
@[simp]
theorem unitHom_extension : unitHom H X χ ρ ≫ extension H X χ σ f hf = f := by
  rw [unitHom, Category.assoc, Category.assoc, copy_extension, extensionLeg,
    Iso.hom_inv_id_assoc, ← Category.assoc, hEquiv, Category.assoc, autHom_comp, ← map_mul]
  rw [show (baseCoset H).out * ((baseRep H)⁻¹ : H).val = 1 from mul_inv_cancel _, map_one]
  exact Category.comp_id _

/-- The extension is uniquely determined among equivariant arrows by its
value on the identity-field unit. -/
theorem extension_unique (p : space H X χ ⟶ Y)
    (hp : ∀ g : G, actionMap H X χ ρ hχ g ≫ p = p ≫ (σ g).asIso.hom)
    (hu : unitHom H X χ ρ ≫ p = f) : p = extension H X χ σ f hf := by
  have hfield := congrArg (fieldMap.{u, max z v}) hu
  rw [fieldMap_comp, fieldMap_unitHom H X χ ρ hχ] at hfield
  change (fieldMap.{u, max z v} p : Y.field ⟶ K) ≫ 𝟙 K = fieldMap.{u, max z v} f at hfield
  rw [Category.comp_id] at hfield
  apply fixedFieldUnion_hom_ext.{u, v, z} (twistedCopies H X χ) (fieldMap.{u, max z v} f)
    hfield (fieldMap_extension H X χ σ f hf)
  intro c
  change copy H X χ c ≫ p = copy H X χ c ≫ extension H X χ σ f hf
  apply (cancel_epi (twist H X χ c).hom).mp
  rw [← Category.assoc, ← unitHom_comp_actionMap_out H X χ ρ hχ c, Category.assoc, hp,
    ← Category.assoc, hu, copy_extension, extensionLeg, Iso.hom_inv_id_assoc]

private theorem fieldMap_unitHom_comp_intertwines (p : space H X χ ⟶ Y)
    (hp : ∀ g : G, actionMap H X χ ρ hχ g ≫ p = p ≫ (σ g).asIso.hom) (g : G) :
    (χ g).asIso.hom ≫ fieldProjection.{u, max z v}.map (unitHom H X χ ρ ≫ p) =
      fieldProjection.{u, max z v}.map (unitHom H X χ ρ ≫ p) ≫
        fieldProjection.{u, max z v}.map (σ g).asIso.hom := by
  have hu : fieldProjection.{u, max z v}.map (unitHom H X χ ρ) = 𝟙 (op K) :=
    congrArg Quiver.Hom.op (fieldMap_unitHom H X χ ρ hχ)
  have ha : fieldProjection.{u, max z v}.map (actionMap H X χ ρ hχ g) = (χ g).asIso.hom :=
    congrArg Quiver.Hom.op (fieldMap_actionMap H X χ ρ hχ g)
  have he := congrArg (fieldProjection.{u, max z v}.map) (hp g)
  rw [Functor.map_comp, Functor.map_comp, ha] at he
  rw [Functor.map_comp, hu]
  let e : op K ⟶ Y.base := fieldProjection.{u, max z v}.map p
  change (χ g).asIso.hom ≫ 𝟙 (op K) ≫ e =
    (𝟙 (op K) ≫ e) ≫ fieldProjection.{u, max z v}.map (σ g).asIso.hom
  simpa only [Category.id_comp] using he

/-- Restriction along the unit identifies equivariant arrows out of the
induced action with subgroup-equivariant arrows intertwining the field
components of all the larger group's operators. -/
def equivariantHomEquiv :
    {p : space H X χ ⟶ Y // ∀ g : G,
      actionMap H X χ ρ hχ g ≫ p = p ≫ (σ g).asIso.hom} ≃
    {f : withField.{u, max z v} K X ⟶ Y //
      (∀ h : H, (ρ h).asIso.hom ≫ f = f ≫ (σ (h : G)).asIso.hom) ∧
      (∀ g : G, (χ g).asIso.hom ≫ fieldProjection.{u, max z v}.map f =
        fieldProjection.{u, max z v}.map f ≫ fieldProjection.{u, max z v}.map (σ g).asIso.hom)} where
  toFun p := ⟨unitHom H X χ ρ ≫ p.val, by
    constructor
    · intro h
      rw [← Category.assoc, unitHom_comm H X χ ρ hχ, Category.assoc, p.property]
      exact (Category.assoc _ _ _).symm
    · exact fieldMap_unitHom_comp_intertwines H X χ ρ hχ σ p.val p.property⟩
  invFun f := ⟨extension H X χ σ f.val f.property.2,
    actionMap_extension H X χ ρ hχ σ f.val f.property.2 f.property.1⟩
  left_inv p := by
    apply Subtype.ext
    symm
    exact extension_unique H X χ ρ hχ σ _
      (fieldMap_unitHom_comp_intertwines H X χ ρ hχ σ p.val p.property) p.val p.property rfl
  right_inv f := Subtype.ext (unitHom_extension H X χ ρ σ f.val f.property.2 f.property.1)

end Langlands.Analytic.SpaceOverField.SemilinearInduction

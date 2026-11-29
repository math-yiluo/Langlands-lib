import Langlands.Geometry.Analytic.GroundFieldDisjointUnion
import Langlands.Geometry.Analytic.InducedAnalyticSpace

/-! # Coset induction with a specified extension of the coefficient action -/

noncomputable section

open CategoryTheory Opposite

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open PresentedAffinoidAlgebra.InducedAction (correction correction_one correction_mul correction_spec)
open SaturatedAtlasPresentation.InducedSpace (baseCoset baseRep smul_baseCoset correction_baseCoset
  out_smul_baseCoset correction_out_baseCoset)

set_option backward.isDefEq.respectTransparency false

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G] (H : Subgroup G)
  (X : K.CompatibleAnalyticCategory.{u, max z v}) (χ : G →* Aut (op K))

@[reassoc]
theorem autHom_comp {C : Type*} [Category C] {T : C} (a b : Aut T) :
    a.asIso.hom ≫ b.asIso.hom = (b * a).asIso.hom := rfl

/-- Each copy is obtained by extension along the pullback of the inverse
of its chosen coset representative. -/
def twistedCopies (c : G ⧸ H) : K.CompatibleAnalyticCategory.{u, max z v} :=
  (localizedExtend.{u, max z v} (χ c.out⁻¹).asIso.hom.unop).obj X

/-- The comparison from the original space to a copy, with the field
component prescribed by the coset representative. -/
def twist (c : G ⧸ H) : withField.{u, max z v} K X ≅ withField.{u, max z v} K (twistedCopies H X χ c) :=
  (scalarExtensionIso.{u, max z v} (withField.{u, max z v} K X) (χ c.out⁻¹).asIso.hom.unop).symm

@[simp]
theorem projection_twist_inv (c : G ⧸ H) :
    fieldProjection.{u, max z v}.map (twist H X χ c).inv = (χ c.out⁻¹).asIso.hom := rfl

@[simp]
theorem projection_twist_hom (c : G ⧸ H) :
    fieldProjection.{u, max z v}.map (twist H X χ c).hom = (χ c.out).asIso.hom := by
  apply (cancel_epi (χ c.out⁻¹).asIso.hom).mp
  rw [← projection_twist_inv H X χ c, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,
    projection_twist_inv, autHom_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The disjoint union of the actual twisted copies. -/
abbrev space : SpaceOverField.{u, max z v} := fixedFieldUnion.{u, v, z} (twistedCopies H X χ)

/-- The copy inclusion in the analytic fibre over the common field. -/
abbrev copy (c : G ⧸ H) : withField.{u, max z v} K (twistedCopies H X χ c) ⟶ space H X χ :=
  fixedFieldUnionInclusion.{u, v, z} (twistedCopies H X χ) c

/-- The copywise map prescribed by the coset-correction formula. -/
def actionLeg (ρ : H →* Aut (withField.{u, max z v} K X)) (g : G) (c : G ⧸ H) :
    withField.{u, max z v} K (twistedCopies H X χ c) ⟶ space H X χ :=
  (twist H X χ c).inv ≫ (ρ (correction H g c)).asIso.hom ≫
    (twist H X χ (g • c)).hom ≫ copy H X χ (g • c)

variable (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)

include hχ in
private theorem projection_actionLeg (g : G) (c : G ⧸ H) :
    fieldProjection.{u, max z v}.map (actionLeg H X χ ρ g c) = (χ g).asIso.hom := by
  have hcopy : fieldProjection.{u, max z v}.map (copy H X χ (g • c)) = 𝟙 (op K) := rfl
  rw [actionLeg, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    projection_twist_inv, hχ, projection_twist_hom, hcopy]
  change (χ c.out⁻¹).asIso.hom ≫ (χ (correction H g c : G)).asIso.hom ≫
    (χ (g • c).out).asIso.hom ≫ 𝟙 (op K) = (χ g).asIso.hom
  rw [Category.comp_id, autHom_comp_assoc, autHom_comp, ← map_mul, ← map_mul,
    ← mul_assoc, ← correction_spec, mul_assoc, mul_inv_cancel, mul_one]

/-- The action map on the twisted disjoint union. The component maps agree
on the field embedding, so they assemble in the analytic category. -/
def actionMap (g : G) : space H X χ ⟶ space H X χ :=
  fixedFieldUnionDesc.{u, v, z} (twistedCopies H X χ) (χ g).asIso.hom.unop
    (actionLeg H X χ ρ g) fun c => congrArg Quiver.Hom.unop (projection_actionLeg H X χ ρ hχ g c)

@[simp]
theorem fieldMap_actionMap (g : G) :
    fieldMap.{u, max z v} (actionMap H X χ ρ hχ g) = (χ g).asIso.hom.unop :=
  fieldMap_fixedFieldUnionDesc.{u, v, z} _ _ _ _

@[reassoc (attr := simp)]
theorem copy_actionMap (g : G) (c : G ⧸ H) :
    copy H X χ c ≫ actionMap H X χ ρ hχ g = actionLeg H X χ ρ g c :=
  fixedFieldUnionInclusion_desc.{u, v, z} _ _ _ _ _

theorem actionMap_one : actionMap H X χ ρ hχ 1 = 𝟙 (space H X χ) := by
  apply fixedFieldUnion_hom_ext.{u, v, z} (twistedCopies H X χ) (𝟙 K)
  · rw [fieldMap_actionMap, map_one]
    rfl
  · rfl
  · intro c
    rw [copy_actionMap, actionLeg, correction_one, map_one, one_smul]
    change (twist H X χ c).inv ≫ 𝟙 _ ≫ (twist H X χ c).hom ≫ copy H X χ c =
      copy H X χ c ≫ 𝟙 _
    simp

theorem actionMap_mul (g k : G) :
    actionMap H X χ ρ hχ (g * k) = actionMap H X χ ρ hχ k ≫ actionMap H X χ ρ hχ g := by
  apply fixedFieldUnion_hom_ext.{u, v, z} (twistedCopies H X χ) (χ (g * k)).asIso.hom.unop
  · exact fieldMap_actionMap H X χ ρ hχ _
  · rw [fieldMap_comp, fieldMap_actionMap, fieldMap_actionMap, map_mul]
    rfl
  · intro c
    change copy H X χ c ≫ actionMap H X χ ρ hχ (g * k) = _
    rw [copy_actionMap, copy_actionMap_assoc, actionLeg, actionLeg, Category.assoc,
      Category.assoc, Category.assoc, copy_actionMap, actionLeg]
    simp only [Iso.hom_inv_id_assoc, correction_mul, map_mul, autHom_comp_assoc]
    exact congrArg (fun j => (twist H X χ c).inv ≫
      (ρ (correction H g (k • c)) * ρ (correction H k c)).asIso.hom ≫
      (twist H X χ j).hom ≫ copy H X χ j) (mul_smul g k c)

/-- The algebraic action of `G` on the coset-indexed twisted copies. -/
def inducedAction : Action SpaceOverField.{u, max z v} G where
  V := space H X χ
  ρ :=
    { toFun := fun g => End.of (actionMap H X χ ρ hχ g)
      map_one' := End.ext (actionMap_one H X χ ρ hχ)
      map_mul' := fun g k => End.ext (actionMap_mul H X χ ρ hχ g k) }

@[simp]
theorem inducedAction_ρ (g : G) :
    ((inducedAction H X χ ρ hχ).ρ g).asHom = actionMap H X χ ρ hχ g := rfl

/-- The identity-field map of the original space into the base coset.
The chosen representative of that coset is corrected by its subgroup action. -/
def unitHom : withField.{u, max z v} K X ⟶ space H X χ :=
  (ρ (baseRep H)⁻¹).asIso.hom ≫ (twist H X χ (baseCoset H)).hom ≫ copy H X χ (baseCoset H)

include hχ in
@[simp]
theorem fieldMap_unitHom : fieldMap.{u, max z v} (unitHom H X χ ρ) = 𝟙 K := by
  have hcopy : fieldProjection.{u, max z v}.map (copy H X χ (baseCoset H)) = 𝟙 (op K) := rfl
  have h : fieldProjection.{u, max z v}.map (unitHom H X χ ρ) = 𝟙 (op K) := by
    rw [unitHom, Functor.map_comp, Functor.map_comp, projection_twist_hom, hcopy, hχ]
    change (χ ((baseRep H)⁻¹ : H).val).asIso.hom ≫ (χ (baseCoset H).out).asIso.hom ≫
      𝟙 (op K) = 𝟙 (op K)
    rw [Category.comp_id, autHom_comp, ← map_mul]
    rw [show (baseCoset H).out * ((baseRep H)⁻¹ : H).val = 1 from mul_inv_cancel _,
      map_one]
    rfl
  exact congrArg Quiver.Hom.unop h

theorem unitHom_comm (h : H) :
    (ρ h).asIso.hom ≫ unitHom H X χ ρ =
      unitHom H X χ ρ ≫ actionMap H X χ ρ hχ h := by
  rw [unitHom, Category.assoc, Category.assoc, copy_actionMap, actionLeg,
    Iso.hom_inv_id_assoc, correction_baseCoset, smul_baseCoset]
  rw [autHom_comp_assoc, autHom_comp_assoc, ← map_mul, ← map_mul]
  congr 3
  group

/-- Translating the unit by a chosen representative gives that copy with
its prescribed field isomorphism. -/
@[reassoc]
theorem unitHom_comp_actionMap_out (c : G ⧸ H) :
    unitHom H X χ ρ ≫ actionMap H X χ ρ hχ c.out =
      (twist H X χ c).hom ≫ copy H X χ c := by
  rw [unitHom, Category.assoc, Category.assoc, copy_actionMap, actionLeg,
    Iso.hom_inv_id_assoc, correction_out_baseCoset, out_smul_baseCoset,
    autHom_comp_assoc, ← map_mul, mul_inv_cancel, map_one]
  exact Category.id_comp _

/-- Regard the given homomorphism to analytic automorphisms as an action object. -/
abbrev originalAction : Action SpaceOverField.{u, max z v} H :=
  ⟨withField.{u, max z v} K X, Aut.toEnd.comp ρ⟩

/-- The identity-field inclusion of the original action into the restricted
induced action. -/
def unit : originalAction H X ρ ⟶ (Action.res _ H.subtype).obj (inducedAction H X χ ρ hχ) where
  hom := unitHom H X χ ρ
  comm h := unitHom_comm H X χ ρ hχ h

end Langlands.Analytic.SpaceOverField.SemilinearInduction

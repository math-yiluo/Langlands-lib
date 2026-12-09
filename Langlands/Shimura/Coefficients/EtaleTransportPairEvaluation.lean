import Langlands.Shimura.Coefficients.EtaleAssociatedTransportChart
import Langlands.Shimura.Coefficients.EtaleReverseTransportEvaluation

/-! # Evaluation of a transporter followed by reverse transport -/

noncomputable section

namespace Langlands.Shimura.Coefficients.EtaleTransportDatum

open CategoryTheory Opposite AlgebraicGeometry Langlands.Geometry Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {R : Type u} [CommRing R]
variable {X Z : Scheme.{u}} {f g : Z ⟶ X} [Etale f] [Etale g]
variable {G H : Type u} [Group G] [Group H]
variable {Y : Action X.Etale G} {Y' : Action Z.Etale H}
variable {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}

local notation "Mod" => ModuleCat.{u} R
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology Z) Mod
local notation "S" => (etaleAssociatedFunctor X Y).obj M
local notation "T" => (etaleAssociatedFunctor Z Y').obj M'

variable (forward : EtaleTransportDatum (R := R) f Y Y' M M')
variable (backward : EtaleTransportDatum (R := R) g Y Y' M M')

/-- Lifts into the two transporter covers that induce the same lift in the intermediate cover. -/
structure CompatibleFrame (U : Z.Etale) where
  forwardLift : U ⟶ forward.cover.V
  reverseLift : U ⟶ backward.cover.V
  intermediate_eq : forwardLift ≫ forward.toTarget = reverseLift ≫ backward.toTarget

variable (hY : IsFiniteGeometricTorsor X Y) (hY' : IsFiniteGeometricTorsor Z Y')
variable (c : (Action.res Mod backward.toTargetGroup).obj M' ⟶
  (Action.res Mod backward.toSourceGroup).obj M)

/-- In a compatible frame the composite of forward and weighted reverse transport evaluates by
applying the forward and reverse coefficient maps in order, with the reverse weight. -/
@[reassoc]
theorem weightedComposite_sectionEvaluation {U : Z.Etale}
    (b : CompatibleFrame forward backward U) (d : ℕ) :
    (((inverseImageIsoRestriction f R).hom.app S ≫ forward.sheafMap hY' ≫
        (d • (backward.reverseMap hY c ≫ (inverseImageIsoRestriction g R).inv.app S))).hom.app
      (op U)) ≫
        inverseImageAssociatedSectionEvaluation g Y M (b.reverseLift ≫ backward.toSource) =
      inverseImageAssociatedSectionEvaluation f Y M (b.forwardLift ≫ forward.toSource) ≫
        ((Const).map (d • (forward.coefficient ≫ c.hom))).hom.app (op U) := by
  let E := sheafToPresheaf Z.smallEtaleTopology Mod ⋙ (CategoryTheory.evaluation _ _).obj (op U)
  let CE := Const ⋙ E
  let fIso := (inverseImageIsoRestriction f R).app S
  let gIso := (inverseImageIsoRestriction g R).app S
  let u := forward.sheafMap hY'
  let v := backward.reverseMap hY c
  let right := inverseImageAssociatedSectionEvaluation f Y M (b.forwardLift ≫ forward.toSource)
  let left := inverseImageAssociatedSectionEvaluation g Y M (b.reverseLift ≫ backward.toSource)
  let middle := etaleAssociatedSectionEvaluation Y' M' U (b.reverseLift ≫ backward.toTarget)
  have hf : E.map (fIso.hom ≫ u) ≫ middle = right ≫ CE.map forward.coefficient := by
    change E.map (fIso.hom ≫ u) ≫
      etaleAssociatedSectionEvaluation Y' M' U (b.reverseLift ≫ backward.toTarget) = _
    rw [← b.intermediate_eq, E.map_comp, Category.assoc]
    change E.map fIso.hom ≫ (u.hom.app (op U) ≫
      etaleAssociatedSectionEvaluation Y' M' U (b.forwardLift ≫ forward.toTarget)) = _
    rw [sheafMap_sectionEvaluation]
    simp only [right, inverseImageAssociatedSectionEvaluation_etale, Category.assoc]
    rfl
  have hg : E.map (v ≫ gIso.inv) ≫ left = middle ≫ CE.map c.hom := by
    rw [E.map_comp, Category.assoc]
    have he : E.map gIso.inv ≫ left =
        restrictedAssociatedSectionEvaluation Y M (b.reverseLift ≫ backward.toSource) := by
      simp only [left, inverseImageAssociatedSectionEvaluation_etale, gIso,
        restrictedAssociatedSectionEvaluation_eq]
      change E.map ((inverseImageIsoRestriction g R).inv.app S) ≫
        E.map ((inverseImageIsoRestriction g R).hom.app S) ≫ _ = _
      rw [← E.map_comp_assoc, Iso.inv_hom_id_app, E.map_id, Category.id_comp]
    rw [he]
    exact backward.reverseMap_sectionEvaluation hY c b.reverseLift
  change E.map (fIso.hom ≫ u ≫ (d • (v ≫ gIso.inv))) ≫ left =
    right ≫ CE.map (d • (forward.coefficient ≫ c.hom))
  rw [← Category.assoc fIso.hom u, E.map_comp]
  simp only [Functor.map_nsmul, Category.assoc, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  rw [hg, ← Category.assoc (E.map (fIso.hom ≫ u)), hf, CE.map_comp, Category.assoc]

end Langlands.Shimura.Coefficients.EtaleTransportDatum

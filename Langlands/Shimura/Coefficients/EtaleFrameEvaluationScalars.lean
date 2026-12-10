import Langlands.Shimura.Coefficients.ConstantScalarCompatibility
import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation

/-! # Evaluation in an étale frame after scalar extension -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry.EtaleCohomologyAction

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X : Scheme.{u}} {G : Type u} [Group G] (Y : Action X.Etale G)
variable (M : Action (ModuleCat.{u} R) G) {Q : X.Etale} (b : Q ⟶ Y.V)

set_option hygiene false in
local notation "J" => X.smallEtaleTopology
set_option hygiene false in
local notation "P" => ((ModuleCat.extendScalars.{u, u, u} φ).mapAction G).obj M
set_option hygiene false in
local notation "res" => ModuleCat.restrictScalars.{u} φ
set_option hygiene false in
local notation "constR" => constantSheaf J (ModuleCat.{u} R)
set_option hygiene false in
local notation "η" => sheafExtensionUnit φ X
set_option hygiene false in
local notation "D" => (constantAssociatedExtendScalarsComparison φ X Y).app M

/-- Evaluate a section of the tensor extension in a chosen frame of the
associated sheaf. -/
def extendedAssociatedSectionEvaluation :
    ((sheafExtendScalars φ X).obj ((etaleAssociatedFunctor X Y).obj M)).obj.obj (op Q) ⟶
      ((constantSheaf J (ModuleCat.{u} S)).obj (P).V).obj.obj (op Q) :=
  (D).hom.app (op Q) ≫ etaleAssociatedSectionEvaluation Y P Q b

/-- In a chosen frame, the associated-sheaf scalar comparison carries the
tensor unit to the tensor unit on the constant sheaf. -/
@[reassoc]
theorem constantAssociatedExtendScalarsComparison_unit_sectionEvaluation :
    ((η).app ((etaleAssociatedFunctor X Y).obj M)).hom.app (op Q) ≫
        (res).map (extendedAssociatedSectionEvaluation φ Y M b) =
      etaleAssociatedSectionEvaluation Y M Q b ≫
        ((η).app ((constR).obj M.V) ≫
          (sheafRestrictScalars φ X).map
            ((constantExtendScalarsIso J φ).hom.app M.V)).hom.app (op Q) := by
  let e := (η).app ((constR).obj M.V) ≫
    (sheafRestrictScalars φ X).map ((constantExtendScalarsIso J φ).hom.app M.V)
  let v := (prod.lift b (𝟙 Q)).op
  have h := congrArg (fun r => r.hom.app (op Q))
    (constantAssociatedExtendScalarsComparison_unit_inclusion φ X Y M)
  change ((η).app ((etaleAssociatedFunctor X Y).obj M)).hom.app (op Q) ≫
      (res).map ((D).hom.app (op Q) ≫ (etaleAssociatedInclusion X Y P).hom.app (op Q)) =
    (etaleAssociatedInclusion X Y M).hom.app (op Q) ≫ e.hom.app (op (Y.V ⨯ Q)) at h
  unfold extendedAssociatedSectionEvaluation etaleAssociatedSectionEvaluation
  rw [← Category.assoc ((D).hom.app (op Q)), Functor.map_comp, ← Category.assoc, h]
  simp only [Category.assoc]
  exact congrArg ((etaleAssociatedInclusion X Y M).hom.app (op Q) ≫ ·)
    (e.hom.naturality v).symm

/-- After a coefficient map out of the tensor extension, evaluation in the
frame gives the adjoint coefficient map on the constant sheaf. -/
@[reassoc]
theorem constantAssociatedExtendScalarsComparison_unit_map_sectionEvaluation
    {N : Action (ModuleCat.{u} S) G} (q : P ⟶ N) :
    ((η).app ((etaleAssociatedFunctor X Y).obj M)).hom.app (op Q) ≫
        (res).map ((D ≫ (etaleAssociatedFunctor X Y).map q).hom.app (op Q)) ≫
        (res).map (etaleAssociatedSectionEvaluation Y N Q b) ≫
        ((constantRestrictScalarsIso J φ).hom.app N.V).hom.app (op Q) =
      etaleAssociatedSectionEvaluation Y M Q b ≫
        ((constR).map ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv
          M.V N.V q.hom)).hom.app (op Q) := by
  let c := (constantExtendScalarsIso J φ).hom.app M.V
  let γ := (constantRestrictScalarsIso J φ).hom
  let constS := constantSheaf J (ModuleCat.{u} S)
  have hn := congrArg (fun r => r.hom.app (op Q)) (γ.naturality q.hom)
  change (res).map ((constS.map q.hom).hom.app (op Q)) ≫ (γ.app N.V).hom.app (op Q) =
    (γ.app (P).V).hom.app (op Q) ≫ ((constR).map ((res).map q.hom)).hom.app (op Q) at hn
  have hu := congrArg (fun r => r.hom.app (op Q)) (constantScalarChange_unit J φ M.V)
  change ((η).app ((constR).obj M.V) ≫ (sheafRestrictScalars φ X).map c).hom.app (op Q) ≫
      (γ.app (P).V).hom.app (op Q) =
    ((constR).map ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).unit.app M.V)).hom.app
      (op Q) at hu
  let j := ((etaleAssociatedFunctor X Y).map q).hom.app (op Q)
  have he := congrArg (fun r => (res).map r) (etaleAssociatedSectionEvaluation_natural q b)
  change (res).map (j ≫ etaleAssociatedSectionEvaluation Y N Q b) =
    (res).map (etaleAssociatedSectionEvaluation Y (P) Q b ≫
      (constS.map q.hom).hom.app (op Q)) at he
  simp only [Functor.map_comp] at he
  have hEval := constantAssociatedExtendScalarsComparison_unit_sectionEvaluation φ Y M b
  rw [extendedAssociatedSectionEvaluation, Functor.map_comp] at hEval
  change _ ≫ (res).map ((D).hom.app (op Q) ≫ j) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((res).map j), he, Category.assoc, hn,
    ← Category.assoc ((res).map ((D).hom.app (op Q))), ← Category.assoc, hEval]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((γ.app (P).V).hom.app (op Q)), hu]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rfl

end Langlands.Shimura.Coefficients

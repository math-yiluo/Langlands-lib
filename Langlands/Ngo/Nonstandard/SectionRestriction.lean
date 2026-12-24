import Langlands.Ngo.Nonstandard.FieldSections
import Langlands.AlgebraicGeometry.CondensedQbarSpecialization
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverDescent
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ContinuousMapSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections

/-! # Restriction of a condensed module section on the pro-étale site -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory MonObj Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open Functor.LaxMonoidal
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse
attribute [-instance] ModuleRingedComparison.internalPullMonoidal

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private lemma pull_evaluation {P : Sheaf (ProEt.topology Y) Ab.{u+1}}
    (s : 𝟙_ (Sheaf (ProEt.topology Y) Ab.{u+1}) ⟶ P) :
    ((f)^*[Ab.{u+1}].obj P).obj.map (overPullbackObjMkIdIso f).inv.op
      (((upperStarLowerStarAdjunction Ab.{u+1} f).unit.app P).hom.app (op (ProEt.mk (𝟙 Y)))
        (Sheaf.unitHomEval (ProEt.mk (𝟙 Y)) s)) =
    Sheaf.unitHomEval (ProEt.mk (𝟙 X)) (ε (f)^*[Ab.{u+1}] ≫ (f)^*[Ab.{u+1}].map s) := by
  let F := (f)^*[Ab.{u+1}]
  let G := (f)_*[Ab.{u+1}]
  let adj := upperStarLowerStarAdjunction Ab.{u+1} f
  let k := ε F ≫ F.map s
  have e : s ≫ adj.unit.app P = ε G ≫ G.map k := by
    dsimp only [k]
    rw [← adj.unit_app_unit_comp_map_η, Category.assoc, ← Functor.map_comp,
      Functor.Monoidal.η_ε_assoc]
    exact adj.unit.naturality s
  have h := (Sheaf.unitHomEval_comp (J := ProEt.topology Y) (ProEt.mk (𝟙 Y)) s
    (adj.unit.app P)).symm.trans (congrArg (Sheaf.unitHomEval (ProEt.mk (𝟙 Y))) e)
  have hv := h.trans (unitHomEval_ε_comp_lowerStar_map f k)
  let i := overPullbackObjMkIdIso f
  have hi : (ProEt.isTerminalMkId X).from _ = i.hom := (ProEt.isTerminalMkId X).hom_ext _ _
  rw [hi] at hv
  refine (congrArg (fun v => (F.obj P).obj.map i.inv.op v) hv).trans ?_
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, i.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private lemma pull_unit :
    η[(f)^*[Ab.{u+1}].obj (coeff ℓ Y)] ≫ CondensedRing.upperStarUnitHom Λ f (𝟙_ (Modules ℓ Y)) =
      η[coeff ℓ X] ≫ (Functor.Monoidal.εIso (f)^*⟦Λ⟧).hom.hom := by
  let e := Functor.Monoidal.εIso (f)^*⟦Λ⟧
  have h : CondensedRing.upperStarUnitHom Λ f (𝟙_ (Modules ℓ Y)) ≫ e.inv.hom =
      condensedPullbackHom Λ f := by
    dsimp only [e]
    rw [Functor.Monoidal.εIso_inv]
    exact CondensedRing.extendUnitHom_η_upperStar Λ f
  rw [← cancel_mono e.inv.hom, Category.assoc, h, Category.assoc, ← Mod.comp_hom',
    Iso.hom_inv_id, Mod.id_hom']
  exact (IsMonHom.one_hom (condensedPullbackHom Λ f)).trans (Category.comp_id _).symm

private lemma pull_section {N : Modules ℓ Y} (s : 𝟙_ (Modules ℓ Y) ⟶ N) :
    ε (f)^*[Ab.{u+1}] ≫ (f)^*[Ab.{u+1}].map (η[coeff ℓ Y] ≫ s.hom) ≫
      (CondensedRing.upperStarForgetIso Λ f).hom.app N =
    η[coeff ℓ X] ≫ ((Functor.Monoidal.εIso (f)^*⟦Λ⟧).hom ≫ (f)^*⟦Λ⟧.map s).hom := by
  rw [Functor.map_comp, Category.assoc, CondensedRing.upperStarForgetIso_hom_app,
    ← CondensedRing.upperStarUnitHom_map_hom, Mod.comp_hom']
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((f)^*⟦Λ⟧.map s).hom) (pull_unit f ℓ)).trans (Category.assoc _ _ _)))

private def abSectionΓ {P : Sheaf (ProEt.topology Y) Ab.{u+1}}
    (s : 𝟙_ (Sheaf (ProEt.topology Y) Ab.{u+1}) ⟶ P) : (Sheaf.Γ _ Ab.{u+1}).obj P :=
  (Sheaf.ΓNatIsoSheafSections _ _ (ProEt.isTerminalMkId Y)).inv.app P
    (Sheaf.unitHomEval (ProEt.mk (𝟙 Y)) s)

private lemma abSectionΓ_comp {P Q : Sheaf (ProEt.topology Y) Ab.{u+1}}
    (s : 𝟙_ (Sheaf (ProEt.topology Y) Ab.{u+1}) ⟶ P) (g : P ⟶ Q) :
    (Sheaf.Γ _ Ab.{u+1}).map g (abSectionΓ s) = abSectionΓ (s ≫ g) := by
  unfold abSectionΓ
  rw [← ConcreteCategory.comp_apply, ← NatTrans.naturality, ConcreteCategory.comp_apply]
  apply congrArg
  exact (Sheaf.unitHomEval_comp (J := ProEt.topology Y) (ProEt.mk (𝟙 Y)) s g).symm

private lemma abSectionΓ_pull {P : Sheaf (ProEt.topology Y) Ab.{u+1}}
    (s : 𝟙_ (Sheaf (ProEt.topology Y) Ab.{u+1}) ⟶ P) :
    (globalSectionsToUpperStar Ab.{u+1} f).app P (abSectionΓ s) =
      abSectionΓ (ε (f)^*[Ab.{u+1}] ≫ (f)^*[Ab.{u+1}].map s) := by
  unfold abSectionΓ
  rw [globalSectionsToUpperStar_app_eq_germ, ← ConcreteCategory.comp_apply,
    Iso.inv_hom_id_app_assoc, germ, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  apply congrArg
  exact pull_evaluation f s

/-- The underlying global section of a map out of the regular module. -/
def sectionΓ {N : Modules ℓ Y} (s : 𝟙_ (Modules ℓ Y) ⟶ N) :
    (Sheaf.Γ _ Ab.{u+1}).obj N.X :=
  abSectionΓ (η[coeff ℓ Y] ≫ s.hom)

lemma sectionΓ_comp {M N : Modules ℓ Y} (s : 𝟙_ (Modules ℓ Y) ⟶ M) (g : M ⟶ N) :
    (Sheaf.Γ _ Ab.{u+1}).map g.hom (sectionΓ ℓ s) = sectionΓ ℓ (s ≫ g) := by
  unfold sectionΓ
  rw [abSectionΓ_comp, Category.assoc, Mod.comp_hom']

/-- Underlying global sections commute with pullback via the forgetful comparison. -/
lemma sectionΓ_pull {N : Modules ℓ Y} (s : 𝟙_ (Modules ℓ Y) ⟶ N) :
    (Sheaf.Γ _ Ab.{u+1}).map ((CondensedRing.upperStarForgetIso Λ f).hom.app N)
      ((globalSectionsToUpperStar Ab.{u+1} f).app N.X (sectionΓ ℓ s)) =
    sectionΓ ℓ ((Functor.Monoidal.εIso (f)^*⟦Λ⟧).hom ≫ (f)^*⟦Λ⟧.map s) := by
  unfold sectionΓ
  rw [abSectionΓ_pull, abSectionΓ_comp, Category.assoc, pull_section]

end Langlands.Ngo.Nonstandard

import WeilConjectures.SixFunctors.BaseChange.GlobalSections
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianUnit
import WeilConjectures.SixFunctors.Finite.BaseChange
import WeilConjectures.SixFunctors.Finite.GlobalSections

/-! # Sections and cohomology of finite direct images -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

open Etale

section Sections

variable (A : Type v) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

private theorem globalSectionsUpperStarMap_eq_unit {W V : Scheme.{u}} (p : W ⟶ V)
    (F : Sheaf V.smallEtaleTopology A) :
    globalSectionsUpperStarMap A p F =
      (Sheaf.Γ V.smallEtaleTopology A).map ((upperStarLowerStarAdjunction A p).unit.app F) ≫
        (lowerStarCompGlobalSectionsIso A p).hom.app _ := by
  let e := Sheaf.ΓNatIsoSheafSections V.smallEtaleTopology A terminalIsTerminal
  change _ = _ ≫ e.hom.app _ ≫ _ ≫ _
  rw [e.hom.naturality_assoc]
  rfl

private theorem globalSectionsUpperStarMap_counit {W V : Scheme.{u}} (p : W ⟶ V)
    (F : Sheaf W.smallEtaleTopology A) :
    globalSectionsUpperStarMap A p ((lowerStar A p).obj F) ≫
      (Sheaf.Γ W.smallEtaleTopology A).map ((upperStarLowerStarAdjunction A p).counit.app F) =
        (lowerStarCompGlobalSectionsIso A p).hom.app F := by
  let adj := upperStarLowerStarAdjunction A p
  let e := lowerStarCompGlobalSectionsIso A p
  rw [globalSectionsUpperStarMap_eq_unit, Category.assoc]
  change _ ≫ (e.hom.app _ ≫ (Sheaf.Γ W.smallEtaleTopology A).map (adj.counit.app F)) = _
  rw [← e.hom.naturality, Functor.comp_map, ← Category.assoc,
    ← (Sheaf.Γ V.smallEtaleTopology A).map_comp, adj.right_triangle_components]
  exact (congrArg (fun k => k ≫ e.hom.app F)
    ((Sheaf.Γ V.smallEtaleTopology A).map_id ((lowerStar A p).obj F))).trans (Category.id_comp _)

/-- The base-change map on a direct image commutes with pulling back global sections. -/
@[reassoc]
theorem globalSectionsUpperStarMap_baseChange (sq : CommSq g' f' f g)
    (F : Sheaf X.smallEtaleTopology A) :
    globalSectionsUpperStarMap A g ((lowerStar A f).obj F) ≫
      (Sheaf.Γ Y'.smallEtaleTopology A).map ((baseChangeMap A sq).app F) ≫
      (lowerStarCompGlobalSectionsIso A f').hom.app ((upperStar A g').obj F) =
    (lowerStarCompGlobalSectionsIso A f).hom.app F ≫ globalSectionsUpperStarMap A g' F := by
  have hnat := globalSectionsUpperStarMap_naturality (A := A) f' ((baseChangeMap A sq).app F)
  have hcounit := upperStar_map_baseChangeMap_app_counit A sq F
  have hnat' := globalSectionsUpperStarMap_naturality (A := A) g'
    ((upperStarLowerStarAdjunction A f).counit.app F)
  dsimp only [Functor.comp_obj, Functor.id_obj] at hnat hcounit hnat' ⊢
  rw [← globalSectionsUpperStarMap_counit A f' ((upperStar A g').obj F),
    ← Category.assoc ((Sheaf.Γ Y'.smallEtaleTopology A).map ((baseChangeMap A sq).app F)),
    hnat, Category.assoc, ← Functor.map_comp, hcounit, Functor.map_comp]
  rw [globalSectionsUpperStarMap_comp_squareUpperStarIso_assoc A sq, ← hnat',
    ← Category.assoc, globalSectionsUpperStarMap_counit]

/-- Over a cartesian square with finite vertical maps, pulling back sections of the direct
image is an isomorphism whenever pulling back sections of the original sheaf is. -/
theorem isIso_globalSectionsUpperStarMap_lowerStar_of_isPullback {f : X ⟶ Y} [IsFinite f]
    (sq : IsPullback g' f' f g) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (h : IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} g' F)) :
    IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} g
      ((lowerStar AddCommGrpCat.{u + 1} f).obj F)) := by
  have := isIso_baseChangeMap_of_isFinite AddCommGrpCat.{u + 1} sq
  have hi := globalSectionsUpperStarMap_baseChange AddCommGrpCat.{u + 1} sq.toCommSq F
  have hcomp : IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} g
      ((lowerStar AddCommGrpCat.{u + 1} f).obj F) ≫
      (Sheaf.Γ Y'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((baseChangeMap AddCommGrpCat.{u + 1} sq.toCommSq).app F) ≫
      (lowerStarCompGlobalSectionsIso AddCommGrpCat.{u + 1} f').hom.app
        ((upperStar AddCommGrpCat.{u + 1} g').obj F)) :=
    hi.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _
    ((Sheaf.Γ Y'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
      ((baseChangeMap AddCommGrpCat.{u + 1} sq.toCommSq).app F) ≫
    (lowerStarCompGlobalSectionsIso AddCommGrpCat.{u + 1} f').hom.app
      ((upperStar AddCommGrpCat.{u + 1} g').obj F))

end Sections

/-- Leray and exactness of finite direct image identify the two étale cohomology groups. -/
noncomputable def cohomologyFiniteDirectImageIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ) :
    (cohomology AddCommGrpCat.{u + 1} Y q).obj
        ((DerivedCategory.singleFunctor _ 0).obj ((lowerStar AddCommGrpCat.{u + 1} f).obj F)) ≅
      (cohomology AddCommGrpCat.{u + 1} X q).obj ((DerivedCategory.singleFunctor _ 0).obj F) := by
  let A := AddCommGrpCat.{u + 1}
  let K := (DerivedCategory.singleFunctor _ 0).obj F
  let e := Functor.isoWhiskerRight (rightDerivedFunctorLowerStarIsoMapDerivedCategory A f).symm
      (rightDerivedGlobalSections A Y) ≪≫ rightDerivedLowerStarCompRightDerivedGlobalSectionsIso A f
  exact (cohomology A Y q).mapIso (((lowerStar A f).mapDerivedCategorySingleFunctor 0).app F).symm ≪≫
    (DerivedCategory.homologyFunctor A q).mapIso (e.app K)

end Langlands.AlgebraicGeometry

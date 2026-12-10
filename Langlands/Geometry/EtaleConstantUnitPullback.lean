import Langlands.Geometry.EtaleCohomologyExt
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftExt
import WeilConjectures.CategoryTheory.Sites.ModuleCohomologyExt
import WeilConjectures.SixFunctors.BaseChange.DerivedForget
import WeilConjectures.ConstructibleSheaf.Defs
import WeilConjectures.SixFunctors.Etale.ConstantCohomologyExt

/-! # The section `1` of constant étale sheaves under pullback and the coefficient lift

The étale class `etaleUnit R Y : ℤ ⟶ forget((R_Y)↑)` of the section `1` of the constant sheaf
`R_Y`, lifted to `ULift R`-coefficients, is compatible with pullback along a morphism of schemes
(`etaleUnit_pullback`). Along the way: values of morphisms out of constant sheaves at different
terminal objects, the mate `liftUpperStarMate` of the coefficient lift with pullback, and the
identification `ℤ_{Y'} ≅ f^* ℤ_Y` (`constantIntUpperStarIso`) read on global sections. -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.EtaleConstantUnitPullback

set_option autoImplicit false

section ConstantUnits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The units of the constant-sheaf adjunctions at two terminal objects differ by restriction. -/
lemma constantSheafAdj_unit_app_map (D : Type*) [Category* D] [HasWeakSheafify J D] {T T₀ : C}
    (hT : IsTerminal T) (hT₀ : IsTerminal T₀) (ρ : T ⟶ T₀) (a : D) :
    (constantSheafAdj J D hT₀).unit.app a ≫ ((constantSheaf J D).obj a).obj.map ρ.op =
      (constantSheafAdj J D hT).unit.app a := by
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
  have h := (toSheafify J ((Functor.const Cᵒᵖ).obj a)).naturality ρ.op
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp] at h
  rw [Category.id_comp, Category.id_comp]
  exact h.symm

/-- For two adjunctions with the same left adjoint, transposes differ by `rightAdjointUniq`. -/
lemma homEquiv_rightAdjointUniq_hom_app {C' D' : Type*} [Category* C'] [Category* D']
    {F : C' ⥤ D'} {G G' : D' ⥤ C'} (adj1 : F ⊣ G) (adj2 : F ⊣ G') {x : C'} {y : D'}
    (g : F.obj x ⟶ y) :
    adj2.homEquiv _ _ g = adj1.homEquiv _ _ g ≫ (adj1.rightAdjointUniq adj2).hom.app y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (adj1.rightAdjointUniq adj2).hom.naturality g, Adjunction.unit_rightAdjointUniq_hom_app_assoc]

variable [HasSheafify J AddCommGrpCat.{w}]

/-- The section `1` of `ℤ` at one terminal object restricts to the section `1` at another. -/
lemma constantHomEquiv_id_map {T T₀ : C} (hT : IsTerminal T) (hT₀ : IsTerminal T₀) (ρ : T ⟶ T₀) :
    ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))).obj.map ρ.op
        (Sheaf.constantHomEquiv hT₀ _ (𝟙 _)) = Sheaf.constantHomEquiv hT _ (𝟙 _) := by
  simp only [Sheaf.constantHomEquiv, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
    Adjunction.homEquiv_id]
  rw [← constantSheafAdj_unit_app_map J _ hT hT₀ ρ]
  rfl

/-- The value of a morphism out of `ℤ` at one terminal object is the restriction of its value
at another. -/
lemma constantHomEquiv_eq_map {T T₀ : C} (hT : IsTerminal T) (hT₀ : IsTerminal T₀) (ρ : T ⟶ T₀)
    {F : Sheaf J AddCommGrpCat.{w}}
    (f : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    Sheaf.constantHomEquiv hT F f = F.obj.map ρ.op (Sheaf.constantHomEquiv hT₀ F f) := by
  rw [← Sheaf.constantHomEquiv_naturality hT₀ f ρ, constantHomEquiv_id_map J hT hT₀ ρ,
    ← Sheaf.constantHomEquiv_comp, Category.id_comp]

variable {T : C} (hT : IsTerminal T) (Λ : Type w) [CommRing Λ]
  [HasWeakSheafify J (ModuleCat.{w} Λ)]
  [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})] in
/-- The section `1` of `Λ` at one terminal object restricts to the section `1` at another. -/
lemma constantRingHomEquiv_id_map {T₀ : C} (hT₀ : IsTerminal T₀) (ρ : T ⟶ T₀) :
    (Sheaf.constantRing J Λ).obj.map ρ.op (Sheaf.constantRingHomEquiv J hT₀ Λ _ (𝟙 _)) =
      Sheaf.constantRingHomEquiv J hT Λ _ (𝟙 _) := by
  simp only [Sheaf.constantRingHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_id]
  rw [← constantSheafAdj_unit_app_map J _ hT hT₀ ρ]
  rfl

/-- `constantIntToRing` sends the section `1` to the section `1` at every terminal object. -/
lemma constantHomEquiv_constantIntToRing {T₀ : C} (hT₀ : IsTerminal T₀) :
    Sheaf.constantHomEquiv hT _ (Sheaf.constantIntToRing J hT₀ Λ) =
      Sheaf.constantRingHomEquiv J hT Λ _ (𝟙 _) := by
  have h0 : Sheaf.constantHomEquiv hT₀ _ (Sheaf.constantIntToRing J hT₀ Λ) =
      Sheaf.constantRingHomEquiv J hT₀ Λ _ (𝟙 _) := Equiv.apply_symm_apply _ _
  rw [constantHomEquiv_eq_map J hT hT₀ (hT₀.from T), h0,
    ← constantRingHomEquiv_id_map J hT Λ hT₀ (hT₀.from T)]
  rfl

end ConstantUnits


open _root_.AlgebraicGeometry AlgebraicGeometry.Etale
open EtaleInverseImage EtaleDirectImage EtaleDerivedSections EtaleCoefficientUniverseLift
open EtaleDerivedGlobalPullback Langlands.Shimura.Coefficients
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf sheafLiftUnitSheafIso
  coefficientLiftSelfIso)
open EtaleCohomologyExt (sectionsAdj unitPullback)

variable (R : Type u) [CommRing R]

section Mate

variable {Z X : Scheme.{u}} (f : Z ⟶ X)

/-- The lift of the coefficients commutes with the direct image on the nose. -/
def liftDirectImageSquare :
    TwoSquare (directImage f (ModuleCat.{u} R)) (sheafLift R Z) (sheafLift R X)
      ((f)_*[ModuleCat.{u + 1} (LiftRing R)]) where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison `f^*(F↑) ⟶ (f^* F)↑`: the mate of `liftDirectImageSquare`. -/
def liftUpperStarMate :
    TwoSquare (sheafLift R X) (inverseImage f R) ((f)^*[ModuleCat.{u + 1} (LiftRing R)])
      (sheafLift R Z) :=
  (mateEquiv (inverseImageAdjunction f R)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f)).symm
      (liftDirectImageSquare R f)

/-- The lift of the unit of `f^* ⊣ f_*` factors through `liftUpperStarMate`. -/
lemma unit_liftUpperStarMate (F : ModuleSheaf X R) :
    (sheafLift R X).map ((inverseImageAdjunction f R).unit.app F) =
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f).unit.app _ ≫
        (f)_*[ModuleCat.{u + 1} (LiftRing R)].map ((liftUpperStarMate R f).app F) :=
  (Category.comp_id _).symm.trans (unit_mateEquiv_symm (inverseImageAdjunction f R)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f)
    (liftDirectImageSquare R f) F)

end Mate

section LiftUnit

variable (Y : Scheme.{u})

/-- The unit of the constant-sheaf adjunction at `T` is the sheafification map at `T`. -/
lemma constantSheafAdj_unit_app_eq {T : Y.Etale} (hT : IsTerminal T) (D : Type*) [Category* D]
    [HasWeakSheafify Y.smallEtaleTopology D] (a : D) :
    (constantSheafAdj Y.smallEtaleTopology D hT).unit.app a =
      (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj a)).app (op T) := by
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
  rw [Category.id_comp]
  rfl

/-- The lift of the section `1` of `R_Y` is the section `1` of `(ULift R)_Y`. -/
lemma unit_app_sheafLiftUnitSheafIso_inv {T : Y.Etale} (hT : IsTerminal T) :
    (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) hT).unit.app
        (ModuleCat.of (LiftRing R) (LiftRing R)) ≫
        (sheafLiftUnitSheafIso R Y).inv.hom.app (op T) =
      (coefficientLiftSelfIso R).inv ≫ (coefficientLift R).map
        ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) hT).unit.app
          (ModuleCat.of R R)) := by
  have hn : (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) hT).unit.app
        (ModuleCat.of (LiftRing R) (LiftRing R)) ≫
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))).map
          (coefficientLiftSelfIso R).inv).hom.app (op T) =
      (coefficientLiftSelfIso R).inv ≫
        (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) hT).unit.app
          ((coefficientLift R).obj (ModuleCat.of R R)) :=
    (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) hT).unit_naturality _
  have h1 := congrArg (fun φ => φ.app (op T)) (sheafComposeIso_hom_fac Y.smallEtaleTopology
    (coefficientLift R) ((Functor.const Y.Etaleᵒᵖ).obj (ModuleCat.of R R)))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h1
  have h2 : (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) hT).unit.app
        ((coefficientLift R).obj (ModuleCat.of R R)) ≫
        ((sheafComposeNatIso Y.smallEtaleTopology (coefficientLift R)
          (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).hom.app
            ((Functor.const Y.Etaleᵒᵖ).obj (ModuleCat.of R R))).hom.app (op T) =
      (coefficientLift R).map
        ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) hT).unit.app
          (ModuleCat.of R R)) := by
    rw [constantSheafAdj_unit_app_eq, constantSheafAdj_unit_app_eq]
    exact h1
  exact ((reassoc_of% hn) _).trans (congrArg ((coefficientLiftSelfIso R).inv ≫ ·) h2)

end LiftUnit

section SectionsPullback

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y)

/-- The pullback map on global sections, read through `sectionsIso`, is the unit of
`g^* ⊣ g_*` followed by restriction to the terminal object of `Z`. -/
lemma sectionsPullback_app_sectionsIso (F : ModuleSheaf Y R) :
    (sectionsPullback g R).app F ≫ (sectionsIso Z R).hom.app ((inverseImage g R).obj F) =
      (sectionsIso Y R).hom.app F ≫
        ((inverseImageAdjunction g R).unit.app F).hom.app (op (⊤_ Y.Etale)) ≫
        ((inverseImage g R).obj F).obj.map
          (PreservesTerminal.iso (etaleObjectPullback g)).inv.op := by
  have hnat := (sectionsIso Y R).hom.naturality ((inverseImageAdjunction g R).unit.app F)
  simp only [sectionsPullback, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    EtaleDerivedDirectImage.directImageSectionsIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [reassoc_of% hnat]
  rfl

/-- The section of `g^* R_Y` attached to `unitPullback` is the pullback of the section `1`. -/
lemma unit_app_unitPullback :
    (constantSheafAdj Z.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).unit.app
        (ModuleCat.of R R) ≫ (unitPullback g R).hom.app (op (⊤_ Z.Etale)) =
      (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).unit.app
          (ModuleCat.of R R) ≫
        ((inverseImageAdjunction g R).unit.app (unitSheaf Y R)).hom.app (op (⊤_ Y.Etale)) ≫
        ((inverseImage g R).obj (unitSheaf Y R)).obj.map
          (PreservesTerminal.iso (etaleObjectPullback g)).inv.op := by
  have h1 : (constantSheafAdj Z.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).unit.app
        (ModuleCat.of R R) ≫ (unitPullback g R).hom.app (op (⊤_ Z.Etale)) =
      (constantSheafAdj Z.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).homEquiv _ _
        (unitPullback g R) := by
    rw [Adjunction.homEquiv_unit]
    rfl
  have hZ : ((sectionsAdj Z R).rightAdjointUniq (constantSheafAdj Z.smallEtaleTopology
      (ModuleCat.{u} R) terminalIsTerminal)).hom.app ((inverseImage g R).obj (unitSheaf Y R)) =
        (sectionsIso Z R).hom.app _ := rfl
  have hY : (sectionsAdj Y R).unit.app (ModuleCat.of R R) ≫
      (sectionsIso Y R).hom.app (unitSheaf Y R) =
        (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).unit.app
          (ModuleCat.of R R) :=
    Adjunction.unit_rightAdjointUniq_hom_app _ _ _
  rw [h1, homEquiv_rightAdjointUniq_hom_app (sectionsAdj Z R), unitPullback,
    Equiv.apply_symm_apply, Category.assoc, hZ, sectionsPullback_app_sectionsIso,
    reassoc_of% hY]

end SectionsPullback

section ConstantPullback

/-- The unit of `Adjunction.ofNatIsoRight`. -/
lemma ofNatIsoRight_unit_app {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G H : D ⥤ C} (adj : F ⊣ G) (e : G ≅ H) (x : C) :
    (adj.ofNatIsoRight e).unit.app x = adj.unit.app x ≫ e.hom.app _ := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

set_option backward.isDefEq.respectTransparency false in
/-- The identification `f^* A_T ≅ A_S` of weil-conjectures (`Scheme.upperStarConstantSheafIso`),
through the units of the adjunctions: the global section `a` of `A_T`, pulled back to `S`, is the
global section `a` of `A_S`. -/
lemma unit_app_upperStarConstantSheafIso {S T : Scheme.{u}} (f : S ⟶ T) (a : A) :
    (constantSheafAdj T.smallEtaleTopology A terminalIsTerminal).unit.app a ≫
      ((sheafSections T.smallEtaleTopology A).obj (op (⊤_ T.Etale))).map
        ((upperStarLowerStarAdjunction A f).unit.app _ ≫
          (f)_*[A].map ((Scheme.upperStarConstantSheafIso A f).hom.app a)) ≫
      (lowerStarCompSheafSectionsTerminalIso A f).hom.app _ =
    (constantSheafAdj S.smallEtaleTopology A terminalIsTerminal).unit.app a := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    (((constantSheafAdj T.smallEtaleTopology A terminalIsTerminal).comp
        (upperStarLowerStarAdjunction A f)).ofNatIsoRight
      (lowerStarCompSheafSectionsTerminalIso A f))
    (constantSheafAdj S.smallEtaleTopology A terminalIsTerminal) a
  rw [ofNatIsoRight_unit_app, Adjunction.comp_unit_app] at h1
  rw [← h1, Scheme.upperStarConstantSheafIso, Functor.map_comp]
  simp only [Category.assoc]
  congr 2
  have hn := (lowerStarCompSheafSectionsTerminalIso A f).hom.naturality
    ((Scheme.upperStarConstantSheafIso A f).hom.app a)
  exact hn

end ConstantPullback

section EtaleUnit

variable {Y' Y : Scheme.{u}} (f : Y' ⟶ Y)

variable (Y) in
/-- The étale class `ℤ ⟶ forget((R_Y)↑)` of the section `1`. -/
def etaleUnit :
    (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (Etale.sheafForget₂ (LiftRing R) Y).obj ((sheafLift R Y).obj (unitSheaf Y R)) :=
  Sheaf.constantIntToRing Y.smallEtaleTopology (Etale.terminalEtaleIsTerminal Y) (LiftRing R) ≫
    (Etale.sheafForget₂ (LiftRing R) Y).map (sheafLiftUnitSheafIso R Y).inv

/-- The comparison `ℤ_{Y'} ≅ f^* ℤ_Y` of constant abelian étale sheaves. -/
def constantIntUpperStarIso :
    (constantSheaf Y'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≅
      (Etale.upperStar AddCommGrpCat.{u + 1} f).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) :=
  ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} f).app _).symm

variable (Y) in
/-- The value of `etaleUnit` at a terminal object is the lift of the section `1`. -/
lemma constantHomEquiv_etaleUnit {T : Y.Etale} (hT : IsTerminal T) :
    Sheaf.constantHomEquiv hT _ (etaleUnit R Y) =
      ((coefficientLiftSelfIso R).inv ≫ (coefficientLift R).map
        ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) hT).unit.app
          (ModuleCat.of R R))) (1 : LiftRing R) := by
  rw [etaleUnit, Sheaf.constantHomEquiv_comp, constantHomEquiv_constantIntToRing,
    ← unit_app_sheafLiftUnitSheafIso_inv]
  rfl

variable (Y) in
/-- A morphism of sheaves acts on a lifted section through its component. -/
lemma forget_lift_app_apply {F G : ModuleSheaf Y R} (g : F ⟶ G) (U : Y.Etaleᵒᵖ)
    (φ : ModuleCat.of R R ⟶ F.obj.obj U) :
    ((Etale.sheafForget₂ (LiftRing R) Y).map ((sheafLift R Y).map g)).hom.app U
        (((coefficientLiftSelfIso R).inv ≫ (coefficientLift R).map φ) (1 : LiftRing R)) =
      ((coefficientLiftSelfIso R).inv ≫ (coefficientLift R).map (φ ≫ g.hom.app U))
        (1 : LiftRing R) :=
  rfl

/-- The section `1` of `ℤ_Y`, pulled back to `f^* ℤ_Y` and identified with `ℤ_{Y'}`, restricts to
the section `1` at the terminal object of `Y'`. -/
lemma constantHomEquiv_unit_constantIntUpperStarIso :
    ((constantSheaf Y'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).obj.map
        (PreservesTerminal.iso f.Etale).inv.op
      (Sheaf.constantHomEquiv terminalIsTerminal _
        ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).unit.app _ ≫
          (f)_*[AddCommGrpCat.{u + 1}].map (constantIntUpperStarIso f).inv)) =
      Sheaf.constantHomEquiv terminalIsTerminal _ (𝟙 _) := by
  have h := unit_app_upperStarConstantSheafIso AddCommGrpCat.{u + 1} f
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  simp only [Sheaf.constantHomEquiv, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
    Adjunction.homEquiv_unit]
  rw [← h]
  rfl

/-- **The étale class of `1` and the unit of `f^* ⊣ f_*`.** -/
theorem etaleUnit_comp_lift_unit :
    etaleUnit R Y ≫ (Etale.sheafForget₂ (LiftRing R) Y).map ((sheafLift R Y).map
        ((inverseImageAdjunction f R).unit.app (unitSheaf Y R))) =
      (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).unit.app _ ≫
        (f)_*[AddCommGrpCat.{u + 1}].map ((constantIntUpperStarIso f).inv ≫ etaleUnit R Y' ≫
          (Etale.sheafForget₂ (LiftRing R) Y').map ((sheafLift R Y').map (unitPullback f R))) := by
  apply (Sheaf.constantHomEquiv terminalIsTerminal _).injective
  rw [Functor.map_comp, ← Category.assoc, Sheaf.constantHomEquiv_comp]
  rw [constantHomEquiv_etaleUnit, forget_lift_app_apply]
  erw [Sheaf.constantHomEquiv_comp]
  have hT' : IsTerminal (f.Etale.obj (⊤_ Y.Etale)) :=
    terminalIsTerminal.ofIso (PreservesTerminal.iso f.Etale).symm
  apply (ConcreteCategory.bijective_of_isIso
    (((Etale.sheafForget₂ (LiftRing R) Y').obj ((sheafLift R Y').obj
      ((inverseImage f R).obj (unitSheaf Y R)))).obj.map
        (PreservesTerminal.iso f.Etale).inv.op)).1
  have hR := NatTrans.naturality_apply (etaleUnit R Y' ≫ (Etale.sheafForget₂ (LiftRing R) Y').map
      ((sheafLift R Y').map (unitPullback f R))).hom (PreservesTerminal.iso f.Etale).inv.op
    (Sheaf.constantHomEquiv terminalIsTerminal _
      ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).unit.app _ ≫
        (f)_*[AddCommGrpCat.{u + 1}].map (constantIntUpperStarIso f).inv))
  rw [constantHomEquiv_unit_constantIntUpperStarIso] at hR
  refine Eq.trans ?_ hR
  rw [← Sheaf.constantHomEquiv_comp, Category.id_comp, Sheaf.constantHomEquiv_comp,
    constantHomEquiv_etaleUnit, forget_lift_app_apply, unit_app_unitPullback]
  have hP : (PreservesTerminal.iso (etaleObjectPullback f)).inv =
      (PreservesTerminal.iso f.Etale).inv := hT'.hom_ext _ _
  rw [hP]
  rfl

omit [CommRing R] in
/-- `forget₂` commutes with composition followed by a pushforward. -/
lemma forget_comp_lowerStar_eq (Λ : Type (u + 1)) [CommRing Λ]
    {G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    {X H : Sheaf Y'.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (a : G ⟶ (f)_*[ModuleCat.{u + 1} Λ].obj X) (φ : X ⟶ H) :
    @CategoryStruct.comp _ _ ((Etale.sheafForget₂ Λ Y).obj G)
        ((f)_*[AddCommGrpCat.{u + 1}].obj ((Etale.sheafForget₂ Λ Y').obj X))
        ((f)_*[AddCommGrpCat.{u + 1}].obj ((Etale.sheafForget₂ Λ Y').obj H))
        ((Etale.sheafForget₂ Λ Y).map a)
        ((f)_*[AddCommGrpCat.{u + 1}].map ((Etale.sheafForget₂ Λ Y').map φ)) =
      (Etale.sheafForget₂ Λ Y).map (a ≫ (f)_*[ModuleCat.{u + 1} Λ].map φ) := by
  rw [Functor.map_comp]
  rfl

/-- **Étale units and pullback.** The pullback of the étale class of `1`, read through
`ℤ_{Y'} ≅ f^* ℤ_Y`, the comparison with `forget₂` and the mate `liftUpperStarMate`, is the étale
class of `1` on `Y'` followed by the lift of `R_{Y'} ⟶ f^* R_Y`. -/
theorem etaleUnit_pullback :
    (constantIntUpperStarIso f).hom ≫
        (Etale.upperStar AddCommGrpCat.{u + 1} f).map (etaleUnit R Y) ≫
        (Etale.upperStarForget₂ (LiftRing R) f).app ((sheafLift R Y).obj (unitSheaf Y R)) ≫
        (Etale.sheafForget₂ (LiftRing R) Y').map ((liftUpperStarMate R f).app (unitSheaf Y R)) =
      etaleUnit R Y' ≫
        (Etale.sheafForget₂ (LiftRing R) Y').map ((sheafLift R Y').map (unitPullback f R)) := by
  rw [← Iso.eq_inv_comp]
  apply ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← etaleUnit_comp_lift_unit]
  congr 1
  rw [Functor.map_comp, ← Category.assoc, Etale.upperStarForget₂_natTrans_app,
    Etale.unit_comp_lowerStar_map_upperStarForget₂Comparison, unit_liftUpperStarMate]
  exact forget_comp_lowerStar_eq f (LiftRing R) _ _

end EtaleUnit

end Langlands.Geometry.EtaleConstantUnitPullback

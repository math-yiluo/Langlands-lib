import Langlands.Geometry.LambdaAdicWeilSheafInputs
import WeilConjectures.WeilSheaf.CohomologyGeometricEquivalence

/-! # The Weil operator on derived adic global sections -/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Endofunctor
open _root_.AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

universe u

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

section Transport

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The transport of derived global sections through pushforward along a scheme isomorphism,
with the source sheaf and its direct image placed in degree zero. -/
def adicSectionsTransport {X Y : Scheme.{u}} (e : X ≅ Y) (M : AdicSheaf ℓ X) :
    (adicGlobalSections ℓ X).rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (adicGlobalSections ℓ Y).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj ((adicLowerStar ℓ e.hom).obj M)) :=
  (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
      (adicLowerStarCompGlobalSectionsIso ℓ e.hom)).app _ ≪≫
    (adicGlobalSections ℓ Y).rightDerivedFunctor.mapIso
      (((adicLowerStar ℓ e.hom).mapDerivedCategorySingleFunctor 0).app M)

private abbrev adicDerivedSectionsSingle (X : Scheme.{u}) :=
  DerivedCategory.singleFunctor (AdicSheaf ℓ X) 0 ⋙ (adicGlobalSections ℓ X).rightDerivedFunctor

local notation "RΓ₀" => adicDerivedSectionsSingle ℓ

private theorem adicSectionsTransport_naturality {X Y : Scheme.{u}} (e : X ≅ Y)
    {M N : AdicSheaf ℓ X} (f : M ⟶ N) :
    (RΓ₀ X).map f ≫ (adicSectionsTransport ℓ e N).hom =
      (adicSectionsTransport ℓ e M).hom ≫ (RΓ₀ Y).map ((adicLowerStar ℓ e.hom).map f) := by
  simp only [adicSectionsTransport, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.comp_map, Category.assoc]
  erw [(Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
    (adicLowerStarCompGlobalSectionsIso ℓ e.hom)).hom.naturality_assoc]
  simp only [Functor.comp_map, ← Functor.map_comp]
  erw [((adicLowerStar ℓ e.hom).mapDerivedCategorySingleFunctor 0).hom.naturality]
  rfl

private theorem adicSectionsTransport_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (d : Y ≅ Z)
    (M : AdicSheaf ℓ X) :
    (adicSectionsTransport ℓ e M).hom ≫
        (adicSectionsTransport ℓ d ((adicLowerStar ℓ e.hom).obj M)).hom =
      (adicSectionsTransport ℓ (e ≪≫ d) M).hom ≫
        (RΓ₀ Z).map ((adicLowerStarComp ℓ e.hom d.hom).inv.app M) := by
  have hΓ := Functor.rightDerivedFunctorIsoMapDerivedCategoryComp_hom_app_comp
    (adicLowerStarCompGlobalSectionsIso ℓ e.hom) (adicLowerStarCompGlobalSectionsIso ℓ d.hom)
    (adicLowerStarCompGlobalSectionsIso ℓ (e.hom ≫ d.hom)) (adicLowerStarComp ℓ e.hom d.hom)
    (adicLowerStarCompGlobalSectionsIso_hom_app_comp ℓ e.hom d.hom)
    ((DerivedCategory.singleFunctor _ 0).obj M)
  have hS := Functor.mapDerivedCategoryNatIso_comp_hom_app_singleFunctor (adicLowerStar ℓ e.hom)
    (adicLowerStar ℓ d.hom) (adicLowerStar ℓ (e.hom ≫ d.hom))
      (adicLowerStarComp ℓ e.hom d.hom).symm M
  simp only [adicSectionsTransport, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.comp_map, Category.assoc]
  erw [(Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
    (adicLowerStarCompGlobalSectionsIso ℓ d.hom)).hom.naturality_assoc]
  erw [reassoc_of% hΓ]
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp]
  refine congrArg (_ ≫ ·) (congrArg (adicGlobalSections ℓ Z).rightDerivedFunctor.map ?_)
  exact hS

private theorem adicSectionsTransport_congr {X Y : Scheme.{u}} (e d : X ≅ Y)
    (h : e.hom = d.hom) (M : AdicSheaf ℓ X) :
    (adicSectionsTransport ℓ e M).hom ≫ (RΓ₀ Y).map ((adicLowerStarCongr ℓ h).hom.app M) =
      (adicSectionsTransport ℓ d M).hom := by
  have he : e = d := Iso.ext h
  subst d
  have hh : (adicLowerStarCongr ℓ h).hom.app M = 𝟙 _ := by
    apply Mod.hom_ext
    simp only [adicLowerStarCongr_hom_app_hom, lowerStarCongr_rfl, Iso.refl_hom, NatTrans.id_app]
    rfl
  rw [hh, (RΓ₀ Y).map_id]
  exact Category.comp_id _

/-- Derived sections carry the composite of two maps from direct images to the corresponding
composite after global transport. -/
private theorem adicSectionsTransport_map_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (d : Y ≅ Z)
    {M : AdicSheaf ℓ X} {N : AdicSheaf ℓ Y} {P : AdicSheaf ℓ Z}
    (a : (adicLowerStar ℓ e.hom).obj M ⟶ N) (b : (adicLowerStar ℓ d.hom).obj N ⟶ P) :
    (adicSectionsTransport ℓ e M).hom ≫ (RΓ₀ Y).map a ≫
        (adicSectionsTransport ℓ d N).hom ≫ (RΓ₀ Z).map b =
      (adicSectionsTransport ℓ (e ≪≫ d) M).hom ≫
        (RΓ₀ Z).map ((adicLowerStarComp ℓ e.hom d.hom).inv.app M ≫
          (adicLowerStar ℓ d.hom).map a ≫ b) := by
  simp only [Functor.comp_map]
  rw [reassoc_of% (adicSectionsTransport_naturality ℓ d a),
    reassoc_of% (adicSectionsTransport_comp ℓ e d M)]
  simp only [Functor.map_comp]

private theorem adicSectionsTransport_refl {X : Scheme.{u}} (M : AdicSheaf ℓ X) :
    (adicSectionsTransport ℓ (Iso.refl X) M).hom ≫
      (RΓ₀ X).map ((adicLowerStarId ℓ X).hom.app M) = 𝟙 _ := by
  let e := Iso.refl X
  let I := adicLowerStarId ℓ X
  let C := adicLowerStarComp ℓ e.hom e.hom
  let h : (e ≪≫ e).hom = e.hom := Category.comp_id _
  let E := adicLowerStarCongr ℓ h
  have hC : C.hom.app M = I.hom.app ((adicLowerStar ℓ e.hom).obj M) ≫ E.inv.app M := by
    apply Mod.hom_ext
    simp only [C, I, E, Mod.comp_hom', adicLowerStarComp_hom_app_hom,
      adicLowerStarId_hom_app_hom, adicLowerStarCongr_inv_app_hom]
    have hE {g g' : X ⟶ X} (hh : g = g') :
        (lowerStarCongr (WeilCoefficients.{u} ℓ) hh.symm).hom.app M.X =
          (lowerStarCongr (WeilCoefficients.{u} ℓ) hh).inv.app M.X := by
      subst g'
      simp only [lowerStarCongr_rfl, Iso.refl_hom, Iso.refl_inv]
    exact (lowerStarComp_id_right_hom_app (WeilCoefficients.{u} ℓ) e.hom M.X).trans
      (congrArg (_ ≫ ·) (hE h))
  have hI : C.inv.app M ≫ (adicLowerStar ℓ e.hom).map (I.hom.app M) ≫ I.hom.app M =
      E.hom.app M ≫ I.hom.app M := by
    have hn := I.hom.naturality (I.hom.app M)
    change (adicLowerStar ℓ e.hom).map (I.hom.app M) ≫ I.hom.app M =
      I.hom.app ((adicLowerStar ℓ e.hom).obj M) ≫ I.hom.app M at hn
    rw [hn, ← cancel_epi (C.hom.app M), Iso.hom_inv_id_app_assoc, hC, Category.assoc,
      Iso.inv_hom_id_app_assoc]
  let t := (adicSectionsTransport ℓ e M).hom ≫ (RΓ₀ X).map (I.hom.app M)
  have ht : t ≫ t = t := by
    refine (Category.assoc _ _ _).trans
      ((adicSectionsTransport_map_comp ℓ e e (I.hom.app M) (I.hom.app M)).trans ?_)
    rw [hI, (RΓ₀ X).map_comp, ← Category.assoc]
    exact congrArg (· ≫ (RΓ₀ X).map (I.hom.app M))
      (adicSectionsTransport_congr ℓ (e ≪≫ e) e h M)
  change t = 𝟙 _
  have : IsIso t := by dsimp only [t]; infer_instance
  rw [← cancel_epi t, ht]
  exact (Category.comp_id t).symm

end Transport

section Weil

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f₀" => (X ↘ Spec (CommRingCat.of k))
local notation "s₀" => (Spec (CommRingCat.of k) ↘ Spec (CommRingCat.of k))
local notation "RΓ₀" => adicDerivedSectionsSingle ℓ

private abbrev weilPushforward (F : WeilSheaf k ℓ X) :
    DerivedCategory (ProEtaleWeilSheaf k ℓ (Spec (.of k))) :=
  (ProEtaleWeilSheaf.lowerStar k ℓ f₀).rightDerivedFunctor.obj
    ((DerivedCategory.singleFunctor _ 0).obj F.obj)

/-- Derived global sections of the underlying adic sheaf of a Weil sheaf. -/
abbrev adicWeilSections (F : WeilSheaf k ℓ X) : DerivedCategory (WeilCoefficients.{u} ℓ) :=
  (adicGlobalSections ℓ (f₀).geometricFiber).rightDerivedFunctor.obj
    ((DerivedCategory.singleFunctor _ 0).obj F.obj.carrier)

/-- The operation on derived global sections induced by the iterated Weil structure. -/
def adicWeilSectionsFrobenius (F : WeilSheaf k ℓ X) (j : ℕ) :
    adicWeilSections F ≅ adicWeilSections F :=
  adicSectionsTransport ℓ ((f₀).geometricGaloisFrobenius ^ j).asIso.symm F.obj.carrier ≪≫
    (adicGlobalSections ℓ (f₀).geometricFiber).rightDerivedFunctor.mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso (F.frobeniusPowIso j))

/-- Exact sections at the geometric point identify Weil cohomology with the cohomology of
 derived global sections of the underlying adic sheaf. -/
private def weilCohomologyIso (F : WeilSheaf k ℓ X) (i : ℤ) :
    (IsoAlgebra.forget _ ⋙ adicGlobalSections ℓ (s₀).geometricFiber).obj
        ((DerivedCategory.homologyFunctor _ i).obj (weilPushforward F)) ≅
      (DerivedCategory.homologyFunctor _ i).obj (adicWeilSections F) :=
  (Functor.mapDerivedCategoryHomologyFunctorIso
      (IsoAlgebra.forget _ ⋙ adicGlobalSections ℓ (s₀).geometricFiber) i).app _ ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso
      ((IsoAlgebra.rightDerivedFunctorMapOfNatIsoCompForgetCompIso
          (adicLowerStarGeometricFiberMapCompFrobeniusIso ℓ f₀
            (comp_over f₀ (Spec (.of k))))
          (adicLowerStarCompGlobalSectionsIso ℓ
            (Scheme.Hom.geometricFiberMap f₀ (comp_over f₀ (Spec (.of k)))))).app _ ≪≫
        (adicGlobalSections ℓ (f₀).geometricFiber).rightDerivedFunctor.mapIso
          (((IsoAlgebra.forget _).mapDerivedCategorySingleFunctor 0).app F.obj))

private def adicWeilGenerator (F : WeilSheaf k ℓ X) :
    adicWeilSections F ≅ adicWeilSections F :=
  adicSectionsTransport ℓ (f₀).geometricGaloisFrobenius.asIso.symm F.obj.carrier ≪≫
    (adicGlobalSections ℓ (f₀).geometricFiber).rightDerivedFunctor.mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso F.obj.str)

private theorem adicWeilSectionsFrobenius_zero (F : WeilSheaf k ℓ X) :
    (adicWeilSectionsFrobenius F 0).hom = 𝟙 _ := by
  let e := ((f₀).geometricGaloisFrobenius ^ 0).asIso.symm
  let M := F.obj.carrier
  let h : e.hom = 𝟙 _ := by dsimp only [e]; rw [pow_zero]; rfl
  let S := RΓ₀ (f₀).geometricFiber
  change (adicSectionsTransport ℓ e M).hom ≫ S.map
    ((adicLowerStarCongr ℓ h).hom.app M ≫ (adicLowerStarId ℓ _).hom.app M) = 𝟙 _
  rw [S.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ S.map ((adicLowerStarId ℓ _).hom.app M))
    (adicSectionsTransport_congr ℓ e (Iso.refl _) h M)).trans (adicSectionsTransport_refl ℓ M)

private theorem adicWeilSectionsFrobenius_succ (F : WeilSheaf k ℓ X) (j : ℕ) :
    (adicWeilSectionsFrobenius F (j + 1)).hom =
      (adicWeilSectionsFrobenius F j).hom ≫ (adicWeilGenerator F).hom := by
  let g := (f₀).geometricGaloisFrobenius
  let e := (g ^ j).asIso.symm
  let d := g.asIso.symm
  let ed := (g ^ (j + 1)).asIso.symm
  let h : ed.hom = (e ≪≫ d).hom := by
    change (g ^ (j + 1)).asIso.inv = (g ^ j).asIso.inv ≫ g.asIso.inv
    rw [pow_succ, Aut.mul_asIso, Iso.trans_inv]
  let S := RΓ₀ (f₀).geometricFiber
  let M := F.obj.carrier
  let a := (F.frobeniusPowIso j).hom
  let b := F.obj.str.hom
  let c := (adicLowerStarComp ℓ e.hom d.hom).inv.app M ≫ (adicLowerStar ℓ d.hom).map a ≫ b
  have hl : (adicWeilSectionsFrobenius F (j + 1)).hom =
      (adicSectionsTransport ℓ ed M).hom ≫ S.map ((adicLowerStarCongr ℓ h).hom.app M ≫ c) := by
    simp only [adicWeilSectionsFrobenius, WeilSheaf.frobeniusPowIso, Iso.trans_hom,
      Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
    rfl
  rw [hl, S.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ S.map c) (adicSectionsTransport_congr ℓ ed (e ≪≫ d) h M)).trans ?_
  exact (adicSectionsTransport_map_comp ℓ e d a b).symm.trans (Category.assoc _ _ _).symm

private theorem weilCohomologyIso_hom_frobenius (F : WeilSheaf k ℓ X) (i : ℤ) :
    (IsoAlgebra.forgetCompIsoOfIso (adicLowerStarCompGlobalSectionsIso ℓ
        (s₀).geometricGaloisFrobenius.asIso.inv)).hom.app
          ((DerivedCategory.homologyFunctor _ i).obj (weilPushforward F)) ≫
        (weilCohomologyIso F i).hom =
      (weilCohomologyIso F i).hom ≫ (DerivedCategory.homologyFunctor _ i).map
        (adicWeilGenerator F).hom := by
  have hG := Functor.mapDerivedCategoryHomologyFunctorIso_hom_app_naturality
    (IsoAlgebra.forgetCompIsoOfIso (adicLowerStarCompGlobalSectionsIso ℓ
      (s₀).geometricGaloisFrobenius.asIso.inv)) i (weilPushforward F)
  have hB := IsoAlgebra.mapDerivedCategoryNatIso_forgetCompIsoOfIso_hom_app_rightDerivedFunctor_obj
    (adicLowerStarGeometricFiberMapCompFrobeniusIso ℓ f₀ (comp_over f₀ (Spec (.of k))))
    (adicLowerStarCompGlobalSectionsIso ℓ (Scheme.Hom.geometricFiberMap f₀
      (comp_over f₀ (Spec (.of k)))))
    (adicLowerStarCompGlobalSectionsIso ℓ (s₀).geometricGaloisFrobenius.asIso.inv)
    (adicLowerStarCompGlobalSectionsIso ℓ (f₀).geometricGaloisFrobenius.asIso.inv)
    (fun M ↦ adicLowerStarCompGlobalSectionsIso_inv_app_comm ℓ _ _ _ _ _ M)
    ((DerivedCategory.singleFunctor _ 0).obj F.obj)
  simp only [weilCohomologyIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [reassoc_of% hG]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp]
  refine congrArg (DerivedCategory.homologyFunctor _ i).map ?_
  erw [reassoc_of% hB]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h₁ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor
    (IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ X)) (WeilSheaf.frobeniusPullback k ℓ X) F.obj
  have h₂ := Functor.mapDerivedCategoryNatIso_hom_app_singleFunctor
    (IsoAlgebra.strNatIso (WeilSheaf.frobeniusPullback k ℓ X)) F.obj
  simp only [adicWeilGenerator, adicSectionsTransport, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Category.assoc]
  have hn := (Functor.rightDerivedFunctorIsoMapDerivedCategoryComp
    (adicLowerStarCompGlobalSectionsIso ℓ (f₀).geometricGaloisFrobenius.asIso.inv)).hom.naturality
    (((IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ X)).mapDerivedCategorySingleFunctor 0).hom.app
      F.obj)
  erw [reassoc_of% hn]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp]
  refine congrArg _ ?_
  rw [Category.assoc, h₂, ← h₁]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]
  rfl

variable [QuasiCompact (X ↘ Spec (.of k))] [QuasiSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Weil cohomology and cohomology of derived global sections have linearly equivalent
carriers in every degree. -/
def weilCohomologyAdicEquiv (F : WeilSheaf k ℓ X) (i : ℤ) :
    (F.cohomology i).carrier ≃ₗ[PadicAlgCl ℓ]
      (WeilCoefficients.toModuleCat ℓ).obj
        ((DerivedCategory.homologyFunctor _ i).obj (adicWeilSections F)) :=
  WeilCoefficients.linearEquivOfIso (weilCohomologyIso F i)

/-- Under the linear equivalence, the `j`-th power of Frobenius acts by the derived
global-sections operator of the iterated Weil structure. -/
theorem weilCohomologyAdicEquiv_frobenius (F : WeilSheaf k ℓ X) (i : ℤ) (j : ℕ)
    (x : (F.cohomology i).carrier) :
    weilCohomologyAdicEquiv F i (((F.cohomology i).frobeniusEnd ^ j) x) =
      ((DerivedCategory.homologyFunctor _ i ⋙ WeilCoefficients.toModuleCat ℓ).map
        (adicWeilSectionsFrobenius F j).hom) (weilCohomologyAdicEquiv F i x) := by
  let e := weilCohomologyAdicEquiv F i
  let H := DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
    WeilCoefficients.toModuleCat ℓ
  have hg (y : (F.cohomology i).carrier) :
      e ((F.cohomology i).frobeniusEnd y) = (H.map (adicWeilGenerator F).hom) (e y) := by
    have h := congrArg (WeilCoefficients.toModuleCat ℓ).map (weilCohomologyIso_hom_frobenius F i)
    simp only [Functor.map_comp] at h
    with_unfolding_all
      change (WeilCoefficients.toModuleCat ℓ).obj
        ((IsoAlgebra.forget _ ⋙ adicGlobalSections ℓ (s₀).geometricFiber).obj
          ((DerivedCategory.homologyFunctor _ i).obj (weilPushforward F))) at y
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) y
  change e (((F.cohomology i).frobeniusEnd ^ j) x) =
    (H.map (adicWeilSectionsFrobenius F j).hom) (e x)
  induction j with
  | zero =>
    rw [pow_zero, adicWeilSectionsFrobenius_zero, H.map_id]
    rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, hg, ih, adicWeilSectionsFrobenius_succ,
      H.map_comp, ModuleCat.comp_apply]

end Weil

end Langlands.Geometry.LambdaAdicWeilSheaf

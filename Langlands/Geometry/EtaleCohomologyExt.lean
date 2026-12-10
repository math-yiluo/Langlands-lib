import Langlands.Geometry.EtaleDerivedResolutionLift
import Langlands.Geometry.EtaleDerivedGlobalNormalization
import Langlands.Cohomology.EtaleSmoothProperInertia.PullbackExt
import Langlands.Cohomology.AcyclicResolution.ExactComparison
import Langlands.Geometry.EtaleInverseImageExact
import Mathlib.Algebra.Category.Grp.Ulift
import WeilConjectures.CategoryTheory.ExtExactFunctorCocycle
import WeilConjectures.CategoryTheory.Abelian.ExtRightDerivedCocycleComparison
import WeilConjectures.Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-! # Étale cohomology as `Ext` from the constant sheaf, and pullback

For a scheme `Y`, a commutative ring `R` and a sheaf `F` of `R`-modules on the small étale site of
`Y`, the Library's étale cohomology `Hᵠ(Y_ét, F) = cohomology Y R q` (right derived functors of
global sections) is identified with `Extᵠ(R_Y, F)` in the category of sheaves of `R`-modules
(`cohomologyExtIso`, after forgetting the module structure and lifting to the universe of morphisms
of étale sheaves). Under this identification the Library's cohomology pullback
`cohomologyPullback g R q` along any morphism of schemes `g : Z ⟶ Y` is the pullback of `Ext`
classes along the exact functor `g^*`, read through the comparison `R_Z ⟶ g^* R_Y`
(`cohomologyExtIso_cohomologyPullback`).

The identification is the comparison of weil-conjectures between `Ext` from an object `A` and the
right derived functors of a functor isomorphic to `Hom(A, -)`, normalized on cocycles of injective
resolutions (`CategoryTheory.InjectiveResolution.exists_ext_rightDerived_cocycle_comparison`), for
`A = R_Y` and `Hom(R_Y, M) ≅ Γ(Y, M)`. The pullback square is checked on cocycles: on the Library
side with `cohomologyPullback_resolutionLift`, on the `Ext` side with
`mk₀_comp_mapExactFunctor_extMk`, a consequence of weil-conjectures'
`CategoryTheory.InjectiveResolution.ext_mapExactFunctor_cocycle`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex

namespace Langlands.Geometry.EtaleCohomologyExt

set_option autoImplicit false

section Generic

/-- A cocycle from a single complex does not depend on the presentation of its morphism or of the
next degree. -/
lemma fromSingleMk_congr {C : Type w} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {X : C} {K : CochainComplex C ℤ} {p q : ℤ} {f f' : X ⟶ K.X q} (hff : f = f') {n : ℤ}
    (h : p + n = q) (q₁ q₂ : ℤ) (hq₁ : q + 1 = q₁) (hq₂ : q + 1 = q₂)
    (hf₁ : f ≫ K.d q q₁ = 0) (hf₂ : f' ≫ K.d q q₂ = 0) :
    Cocycle.fromSingleMk f h q₁ hq₁ hf₁ = Cocycle.fromSingleMk f' h q₂ hq₂ hf₂ := by
  subst hff
  ext : 1
  rfl

variable {C : Type w} {D : Type w'} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
  [HasExt.{v} C] [HasExt.{v} D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

set_option backward.isDefEq.respectTransparency false in
/-- **An exact functor on `Ext` classes of cocycles of an injective resolution.** Let
`J` be an injective resolution of `B`, `I'` one of `L B` and `lam : L(J) ⟶ I'` a cochain map
over `L B`. For a cocycle `s : A ⟶ J^q` and `α : A' ⟶ L A`, the class `α ∘ L(s)` is the class of
the cocycle `α ≫ L(s) ≫ lam^q` of `I'`. -/
theorem mk₀_comp_mapExactFunctor_extMk {A B : C} {A' : D} (α : A' ⟶ L.obj A)
    (J : InjectiveResolution B) (I' : InjectiveResolution (L.obj B))
    (lam : (L.mapHomologicalComplex _).obj J.cocomplex ⟶ I'.cocomplex)
    (hlam : Langlands.Cohomology.AcyclicResolution.mapResolutionAugmentation L J.ι ≫ lam = I'.ι)
    (q : ℕ) (s : A ⟶ J.cocomplex.X q) (hs : s ≫ J.cocomplex.d q (q + 1) = 0) :
    (Abelian.Ext.mk₀ α).comp ((J.extMk s (q + 1) rfl hs).mapExactFunctor L) (zero_add q) =
      I'.extMk (α ≫ L.map s ≫ lam.f q) (q + 1) rfl (by
        have hc := lam.comm q (q + 1)
        dsimp only [Functor.mapHomologicalComplex_obj_d] at hc
        rw [Category.assoc, Category.assoc, hc, ← L.map_comp_assoc, hs, L.map_zero, zero_comp,
          comp_zero]) := by
  let e := ComplexShape.embeddingUpNat
  let φ : (L.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ I'.cochainComplex :=
    (Langlands.Cohomology.DerivedPlus.mapExtendIso L J.cocomplex e).inv ≫
      HomologicalComplex.extendMap lam e
  have hφf : ∀ (n : ℤ) (k : ℕ) (h : k = n),
      L.map (J.cochainComplexXIso n k h).inv ≫ φ.f n =
        lam.f k ≫ (I'.cochainComplexXIso n k h).inv := by
    intro n k h
    have h' : e.f k = n := by simpa [e] using h
    have key := Langlands.Geometry.EtaleDerivedGlobalPullback.mapExtendIso_inv_f_comp_extendXIso_hom
      L J.cocomplex e h'
    simp only [φ, HomologicalComplex.comp_f, HomologicalComplex.extendMap_f lam e h']
    erw [reassoc_of% key]
    rw [← L.map_comp_assoc]
    have hid : (HomologicalComplex.extendXIso J.cocomplex ComplexShape.embeddingUpNat h).inv ≫
        (HomologicalComplex.extendXIso J.cocomplex e h').hom = 𝟙 _ := Iso.inv_hom_id _
    simp only [InjectiveResolution.cochainComplexXIso, hid, L.map_id, Category.id_comp]
    rfl
  have hφ : Nonempty (Homotopy
      ((L.mapHomologicalComplex (.up ℤ)).map J.ι' ≫ φ)
      ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app B ≫ I'.ι')) := by
    refine ⟨Homotopy.ofEq ?_⟩
    rw [← cancel_epi ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).inv.app B)]
    refine HomologicalComplex.from_single_hom_ext ?_
    have h0 := congrArg (fun f => HomologicalComplex.Hom.f f 0) hlam
    simp only [HomologicalComplex.comp_f,
      Langlands.Cohomology.AcyclicResolution.mapResolutionAugmentation_f_zero] at h0
    simp only [HomologicalComplex.comp_f, InjectiveResolution.ι'_f_zero,
      Functor.mapHomologicalComplex_map_f, Iso.inv_hom_id_app_assoc, Functor.map_comp,
      Category.assoc, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    rw [hφf 0 0 rfl, reassoc_of% h0]
    simp
  have ha : (s ≫ (J.cochainComplexXIso q q rfl).inv) ≫ J.cochainComplex.d (q : ℤ) ((q : ℤ) + 1)
      = 0 := by
    rw [J.cochainComplex_d (q : ℤ) ((q : ℤ) + 1) q (q + 1) rfl (by push_cast; rfl)]
    simp [reassoc_of% hs]
  have ha' : (α ≫ L.map (s ≫ (J.cochainComplexXIso q q rfl).inv) ≫ φ.f (q : ℤ)) ≫
      I'.cochainComplex.d (q : ℤ) ((q : ℤ) + 1) = 0 := by
    have hc := φ.comm (q : ℤ) ((q : ℤ) + 1)
    dsimp only [Functor.mapHomologicalComplex_obj_d] at hc
    simp only [Category.assoc, hc, ← L.map_comp_assoc, ha, L.map_zero, zero_comp, comp_zero]
  have key := InjectiveResolution.ext_mapExactFunctor_cocycle L α J I' φ hφ q _ ha ha'
  have e1 : J.extMk s (q + 1) rfl hs = J.extEquivCohomologyClass.symm
      (.mk (Cocycle.fromSingleMk (s ≫ (J.cochainComplexXIso q q rfl).inv) (zero_add _)
        ((q : ℤ) + 1) rfl ha)) := by
    simp only [InjectiveResolution.extMk]
    congr 2
  rw [e1, key]
  simp only [InjectiveResolution.extMk]
  congr 2
  refine fromSingleMk_congr ?_ _ _ _ _ _ _ _
  rw [L.map_comp, Category.assoc, hφf q q rfl]
  simp only [Category.assoc]

end Generic

section Geometric

open _root_.AlgebraicGeometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y) (R : Type u) [CommRing R]

variable (Y) in
/-- The constant-sheaf adjunction, with the Library's global sections as right adjoint. -/
def sectionsAdj : constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R) ⊣ sections Y R :=
  constantSheafΓAdj Y.smallEtaleTopology (ModuleCat.{u} R)

/-- The comparison `R_Z ⟶ g^* R_Y` of constant sheaves: the morphism out of `R_Z` that
corresponds to the pullback of the section `1` of `R_Y`. -/
def unitPullback : unitSheaf Z R ⟶ (inverseImage g R).obj (unitSheaf Y R) :=
  ((sectionsAdj Z R).homEquiv _ _).symm
    ((sectionsAdj Y R).unit.app (ModuleCat.of R R) ≫
      (sectionsPullback g R).app (unitSheaf Y R))

/-- The section of `g^* M` attached to `unitPullback ≫ g^*(s)` is the pullback of the section of
`M` attached to `s : R_Y ⟶ M`. -/
theorem homEquiv_unitPullback_comp (M : ModuleSheaf Y R) (s : unitSheaf Y R ⟶ M) :
    (sectionsAdj Z R).homEquiv _ _
        (unitPullback g R ≫ (inverseImage g R).map s) =
      (sectionsAdj Y R).homEquiv _ _ s ≫
        (sectionsPullback g R).app M := by
  rw [Adjunction.homEquiv_naturality_right, unitPullback, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  simp only [Category.assoc]
  congr 1
  exact ((sectionsPullback g R).naturality s).symm

variable (Y) in
/-- Global sections as abelian groups in the universe of morphisms of étale sheaves. -/
abbrev sectionsAb : ModuleSheaf Y R ⥤ AddCommGrpCat.{u + 1} :=
  sections Y R ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}

variable (Y) in
/-- Morphisms out of the constant sheaf `R_Y` are global sections. -/
def unitHomAddEquiv (M : ModuleSheaf Y R) :
    (unitSheaf Y R ⟶ M) ≃+ ULift.{u + 1} ((sections Y R).obj M) :=
  have := (sectionsAdj Y R).left_adjoint_additive
  ((sectionsAdj Y R).homAddEquiv _ M).trans
    ((ModuleCat.selfHomAddEquiv R _).trans AddEquiv.ulift.symm)

theorem unitHomAddEquiv_apply (M : ModuleSheaf Y R) (s : unitSheaf Y R ⟶ M) :
    unitHomAddEquiv Y R M s =
      ULift.up (((sectionsAdj Y R).homEquiv _ _ s).hom 1) :=
  rfl

variable (Y) in
/-- Morphisms out of `R_Y` are global sections, naturally: the isomorphism
`Hom(R_Y, -) ≅ sectionsAb`. -/
def unitHomIso : preadditiveCoyoneda.obj (Opposite.op (unitSheaf Y R)) ≅ sectionsAb Y R :=
  NatIso.ofComponents (fun M => (unitHomAddEquiv Y R M).toAddCommGrpIso) (by
    intro M N f
    ext (s : unitSheaf Y R ⟶ M)
    change ULift.up (((sectionsAdj Y R).homEquiv _ _ (s ≫ f)).hom 1) =
      ULift.up ((sections Y R).map f (((sectionsAdj Y R).homEquiv _ _ s).hom 1))
    rw [Adjunction.homEquiv_naturality_right]
    rfl)

end Geometric

section HomologyMap

variable {C : Type w} [Category.{v} C] [Abelian C]

/-- For a functor `G` preserving homology, the homology class map of `S.map G` followed by the
comparison with `G` of the homology of `S` is the comparison of cycles followed by `G` of the
homology class map of `S`. -/
lemma homologyπ_comp_mapHomologyIso_hom {D : Type w'} [Category.{v'} D] [Abelian D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.PreservesHomology] (S : ShortComplex C)
    [S.HasHomology] [(S.map G).HasHomology] :
    (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom =
      (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
  let hl := S.leftHomologyData
  have e1 := (hl.map G).homologyπ_comp_homologyIso_hom
  have e2 := hl.π_comp_homologyIso_inv
  calc (S.map G).homologyπ ≫ (S.mapHomologyIso G).hom
      = (S.map G).homologyπ ≫ (hl.map G).homologyIso.hom ≫ G.map hl.homologyIso.inv := by
        rw [hl.mapHomologyIso_eq G]; rfl
    _ = (hl.map G).cyclesIso.hom ≫ (hl.map G).π ≫ G.map hl.homologyIso.inv :=
        (reassoc_of% e1) (G.map hl.homologyIso.inv)
    _ = (hl.map G).cyclesIso.hom ≫ G.map (hl.π ≫ hl.homologyIso.inv) := by
        rw [G.map_comp]; rfl
    _ = (hl.map G).cyclesIso.hom ≫ G.map hl.cyclesIso.inv ≫ G.map S.homologyπ := by
        rw [e2, G.map_comp]; rfl
    _ = (S.mapCyclesIso G).hom ≫ G.map S.homologyπ := by
        rw [hl.mapCyclesIso_eq G]
        exact (Category.assoc _ _ _).symm

end HomologyMap

section Comparison

open _root_.AlgebraicGeometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)

variable (R : Type u) [CommRing R]

/-- Forgetting the module structure and lifting to the universe of morphisms of étale
sheaves. -/
abbrev toAb : ModuleCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

instance : (toAb R).Additive where
  map_add := by
    intros
    ext
    rfl

instance : (toAb R).PreservesHomology := by
  dsimp only [toAb]
  infer_instance

instance (Y : Scheme.{u}) : (sectionsAb Y R).Additive := by
  dsimp only [sectionsAb]
  infer_instance

variable (Y : Scheme.{u}) [HasExt.{u + 1} (ModuleSheaf Y R)]

/-- The comparison of the right derived functors of `sectionsAb` with `Ext` from `R_Y`, normalized
on cocycles of every injective resolution (weil-conjectures,
`CategoryTheory.InjectiveResolution.exists_ext_rightDerived_cocycle_comparison`). -/
def extComparison :=
  (exists_ext_rightDerived_cocycle_comparison (unitSheaf Y R) (sectionsAb Y R)
    (unitHomIso Y R)).choose

variable {Y R} in
/-- **Étale cohomology as `Ext` from the constant sheaf.** The additive isomorphism
`Hᵠ(Y_ét, F) ≅ Extᵠ(R_Y, F)`, after forgetting the module structure and lifting universes. -/
def cohomologyExtIso (F : ModuleSheaf Y R) (q : ℕ) :
    (toAb R).obj ((cohomology Y R q).obj F) ≅
      AddCommGrpCat.of (Abelian.Ext (unitSheaf Y R) F q) :=
  let J := injectiveResolution F
  let K := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  (toAb R).mapIso (J.isoRightDerivedObj (sections Y R) q) ≪≫
    ((K.sc q).mapHomologyIso (toAb R)).symm ≪≫
    (J.isoRightDerivedObj (sectionsAb Y R) q).symm ≪≫ (extComparison R Y q).app F

variable {Y R} in
/-- **`cohomologyExtIso` on a cocycle.** Let `J` be the chosen injective resolution of `F` and `c`
a cycle of `Γ(Y, J^•)` in degree `q`. If the global section `c` corresponds to `s : R_Y ⟶ J^q`, the
class of `c` corresponds to the `Ext` class of the cocycle `s`. -/
theorem cohomologyExtIso_hom_homologyπ (F : ModuleSheaf Y R) (q : ℕ)
    (c : (((sections Y R).mapHomologicalComplex _).obj (injectiveResolution F).cocomplex).cycles q)
    (s : unitSheaf Y R ⟶ (injectiveResolution F).cocomplex.X q)
    (hs : s ≫ (injectiveResolution F).cocomplex.d q (q + 1) = 0)
    (hsc : ((sectionsAdj Y R).homEquiv _ _ s).hom 1 =
      (((sections Y R).mapHomologicalComplex _).obj (injectiveResolution F).cocomplex).iCycles q c) :
    (cohomologyExtIso F q).hom (ULift.up
      (((injectiveResolution F).isoRightDerivedObj (sections Y R) q).inv
        ((((sections Y R).mapHomologicalComplex _).obj
          (injectiveResolution F).cocomplex).homologyπ q c))) =
      (injectiveResolution F).extMk s (q + 1) rfl hs := by
  let J := injectiveResolution F
  let K := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let S := K.sc q
  let c' : (S.map (toAb R)).cycles := (S.mapCyclesIso (toAb R)).inv (ULift.up c)
  have hc' : (S.map (toAb R)).iCycles c' = ULift.up (K.iCycles q c) := by
    have e : (S.mapCyclesIso (toAb R)).inv ≫ (S.map (toAb R)).iCycles = (toAb R).map S.iCycles := by
      rw [← S.mapCyclesIso_hom_iCycles (toAb R), Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom e (ULift.up c)
  have hπ : ((S.mapHomologyIso (toAb R)).inv ((toAb R).map S.homologyπ (ULift.up c))) =
      (S.map (toAb R)).homologyπ c' := by
    have e : (toAb R).map S.homologyπ ≫ (S.mapHomologyIso (toAb R)).inv =
        (S.mapCyclesIso (toAb R)).inv ≫ (S.map (toAb R)).homologyπ := by
      rw [Iso.comp_inv_eq, Category.assoc, homologyπ_comp_mapHomologyIso_hom, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom e (ULift.up c)
  have hnorm := (exists_ext_rightDerived_cocycle_comparison (unitSheaf Y R) (sectionsAb Y R)
    (unitHomIso Y R)).choose_spec F J q s hs c' (hc'.trans (congrArg ULift.up hsc.symm))
  have h3 := congrArg (ConcreteCategory.hom (J.isoRightDerivedObj (sectionsAb Y R) q).inv) hnorm
  rw [Iso.hom_inv_id_apply] at h3
  have h4 : (toAb R).map ((J.isoRightDerivedObj (sections Y R) q).hom)
      (ULift.up ((J.isoRightDerivedObj (sections Y R) q).inv (K.homologyπ q c))) =
      (toAb R).map S.homologyπ (ULift.up c) := by
    change ULift.up ((J.isoRightDerivedObj (sections Y R) q).hom
      ((J.isoRightDerivedObj (sections Y R) q).inv (K.homologyπ q c))) = _
    erw [Iso.inv_hom_id_apply]
    rfl
  have hdef : (cohomologyExtIso F q).hom =
      (toAb R).map (J.isoRightDerivedObj (sections Y R) q).hom ≫
        (S.mapHomologyIso (toAb R)).inv ≫ (J.isoRightDerivedObj (sectionsAb Y R) q).inv ≫
          (extComparison R Y q).hom.app F := rfl
  rw [hdef]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h4,
    hπ, ← h3]
  exact ConcreteCategory.congr_hom ((extComparison R Y q).inv_hom_id_app F) _

variable {Y R} in
/-- **`cohomologyExtIso` is natural in the sheaf.** For `ψ : F ⟶ G`, the map `Hᵠ(Y_ét, F) ⟶
Hᵠ(Y_ét, G)` becomes `e ↦ e ∘ ψ` on `Ext` classes. -/
theorem cohomologyExtIso_naturality {F G : ModuleSheaf Y R} (ψ : F ⟶ G) (q : ℕ) :
    (toAb R).map ((cohomology Y R q).map ψ) ≫ (cohomologyExtIso G q).hom =
      (cohomologyExtIso F q).hom ≫
        ((Abelian.extFunctor q).obj (Opposite.op (unitSheaf Y R))).map ψ := by
  let JF := injectiveResolution F
  let JG := injectiveResolution G
  let φ : JF.cocomplex ⟶ JG.cocomplex := InjectiveResolution.desc ψ JG JF
  have comm : JF.ι.f 0 ≫ φ.f 0 = ψ ≫ JG.ι.f 0 := InjectiveResolution.desc_commutes_zero ψ JG JF
  have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality ψ JF JG φ comm (sections Y R) q
  have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality ψ JF JG φ comm
    (sectionsAb Y R) q
  have h3 := (extComparison R Y q).hom.naturality ψ
  let KF := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj JF.cocomplex
  let KG := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj JG.cocomplex
  let φK : KF ⟶ KG := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have h4 := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) q).map φK) (toAb R)
  have hF : (cohomologyExtIso F q).hom =
      (toAb R).map (JF.isoRightDerivedObj (sections Y R) q).hom ≫
        ((KF.sc q).mapHomologyIso (toAb R)).inv ≫
          (JF.isoRightDerivedObj (sectionsAb Y R) q).inv ≫ (extComparison R Y q).hom.app F := rfl
  have hG : (cohomologyExtIso G q).hom =
      (toAb R).map (JG.isoRightDerivedObj (sections Y R) q).hom ≫
        ((KG.sc q).mapHomologyIso (toAb R)).inv ≫
          (JG.isoRightDerivedObj (sectionsAb Y R) q).inv ≫ (extComparison R Y q).hom.app G := rfl
  have e1 : (toAb R).map (((sections Y R).rightDerived q).map ψ) ≫
      (toAb R).map (JG.isoRightDerivedObj (sections Y R) q).hom =
      (toAb R).map (JF.isoRightDerivedObj (sections Y R) q).hom ≫
        (toAb R).map (HomologicalComplex.homologyMap φK q) := by
    have h := congrArg (toAb R).map h1
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  have e2 : (toAb R).map (HomologicalComplex.homologyMap φK q) ≫
      ((KG.sc q).mapHomologyIso (toAb R)).inv =
      ((KF.sc q).mapHomologyIso (toAb R)).inv ≫
        HomologicalComplex.homologyMap
          (((sectionsAb Y R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q := h4
  have e3 : HomologicalComplex.homologyMap
        (((sectionsAb Y R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q ≫
        (JG.isoRightDerivedObj (sectionsAb Y R) q).inv =
      (JF.isoRightDerivedObj (sectionsAb Y R) q).inv ≫ ((sectionsAb Y R).rightDerived q).map ψ :=
    h2.symm
  have s1 := (reassoc_of% e1) (((KG.sc q).mapHomologyIso (toAb R)).inv ≫
    (JG.isoRightDerivedObj (sectionsAb Y R) q).inv ≫ (extComparison R Y q).hom.app G)
  have s2 := (reassoc_of% e2) ((JG.isoRightDerivedObj (sectionsAb Y R) q).inv ≫
    (extComparison R Y q).hom.app G)
  have s3 := (reassoc_of% e3) ((extComparison R Y q).hom.app G)
  rw [hF, hG]
  refine s1.trans ?_
  refine (congrArg (fun t => (toAb R).map (JF.isoRightDerivedObj (sections Y R) q).hom ≫ t)
    s2).trans ?_
  refine (congrArg (fun t => (toAb R).map (JF.isoRightDerivedObj (sections Y R) q).hom ≫
    ((KF.sc q).mapHomologyIso (toAb R)).inv ≫ t) s3).trans ?_
  refine (congrArg (fun t => (toAb R).map (JF.isoRightDerivedObj (sections Y R) q).hom ≫
    ((KF.sc q).mapHomologyIso (toAb R)).inv ≫ (JF.isoRightDerivedObj (sectionsAb Y R) q).inv ≫ t)
    h3).trans ?_
  have key : ∀ {W₁ W₂ W₃ W₄ W₅ W₆ : AddCommGrpCat.{u + 1}} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃)
      (c : W₃ ⟶ W₄) (d : W₄ ⟶ W₅) (e : W₅ ⟶ W₆), a ≫ b ≫ c ≫ d ≫ e = (a ≫ b ≫ c ≫ d) ≫ e := by
    intros; simp only [Category.assoc]
  exact key _ _ _ _ _

end Comparison

end Langlands.Geometry.EtaleCohomologyExt

namespace Langlands.Geometry.EtaleCohomologyExt

section Square

open _root_.AlgebraicGeometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)

universe wY wZ wR

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y) (R : Type u) [CommRing R]
  [HasExt.{u + 1} (ModuleSheaf Y R)] [HasExt.{u + 1} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

omit [HasExt.{u + 1} (ModuleSheaf Y R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)] in
/-- A cocycle `s : R_Y ⟶ J^q` attached to a cycle `c` of `Γ(Y, J^•)`: the morphism out of `R_Y`
that corresponds to the global section `c`. -/
lemma exists_cocycle_of_cycle (F : ModuleSheaf Y R) (J : InjectiveResolution F) (q : ℕ)
    (c : (((sections Y R).mapHomologicalComplex _).obj J.cocomplex).cycles q) :
    ∃ (s : unitSheaf Y R ⟶ J.cocomplex.X q) (_ : s ≫ J.cocomplex.d q (q + 1) = 0),
      ((sectionsAdj Y R).homEquiv _ _ s).hom 1 =
        (((sections Y R).mapHomologicalComplex _).obj J.cocomplex).iCycles q c := by
  let K := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let s : unitSheaf Y R ⟶ J.cocomplex.X q := ((sectionsAdj Y R).homEquiv _ _).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (K.iCycles q c)))
  have hs1 : ((sectionsAdj Y R).homEquiv _ _ s).hom 1 = K.iCycles q c := by
    simp [s]
  refine ⟨s, ?_, hs1⟩
  have := (sectionsAdj Y R).left_adjoint_additive
  apply ((sectionsAdj Y R).homAddEquiv _ _).injective
  rw [map_zero, Adjunction.homAddEquiv_apply, Adjunction.homEquiv_naturality_right]
  ext
  change (sections Y R).map (J.cocomplex.d q (q + 1)) (((sectionsAdj Y R).homEquiv _ _ s).hom 1) = 0
  rw [hs1]
  exact ConcreteCategory.congr_hom (K.iCycles_d q (q + 1)) c

/-- **Pullback of étale cohomology is pullback of `Ext` classes.** For a morphism of schemes
`g : Z ⟶ Y`, under `cohomologyExtIso` the Library's cohomology pullback
`Hᵠ(Y_ét, F) ⟶ Hᵠ(Z_ét, g^* F)` becomes `e ↦ α ∘ g^*(e)` on `Extᵠ(R_Y, F) ⟶ Extᵠ(R_Z, g^* F)`,
with `α = unitPullback g R : R_Z ⟶ g^* R_Y`. -/
theorem cohomologyExtIso_cohomologyPullback (F : ModuleSheaf Y R) (q : ℕ)
    (y : (cohomology Y R q).obj F) :
    (cohomologyExtIso ((inverseImage g R).obj F) q).hom
        (ULift.up ((cohomologyPullback g R q).app F y)) =
      (Abelian.Ext.mk₀ (unitPullback g R)).comp
        (((cohomologyExtIso F q).hom (ULift.up y)).mapExactFunctor (inverseImage g R))
        (zero_add q) := by
  let J := injectiveResolution F
  let I' := injectiveResolution ((inverseImage g R).obj F)
  let KY := ((sections Y R).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let KZ := ((sections Z R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex
  let ε := Langlands.Cohomology.AcyclicResolution.mapResolutionAugmentation (inverseImage g R) J.ι
  have : QuasiIso ε := by
    dsimp only [ε]
    infer_instance
  let lam : ((inverseImage g R).mapHomologicalComplex _).obj J.cocomplex ⟶ I'.cocomplex :=
    Langlands.Cohomology.AcyclicResolution.lift ε (𝟙 _) I'.ι
  have hlam : ε ≫ lam = I'.ι := by
    rw [Langlands.Cohomology.AcyclicResolution.comp_lift, CategoryTheory.Functor.map_id,
      Category.id_comp]
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (KY.homologyπ q)).1 inferInstance
    ((J.isoRightDerivedObj (sections Y R) q).hom y)
  have hy : y = (J.isoRightDerivedObj (sections Y R) q).inv (KY.homologyπ q c) := by
    erw [hc, Iso.hom_inv_id_apply]
  obtain ⟨s, hs, hs1⟩ := exists_cocycle_of_cycle R F J q c
  -- the right-hand side
  have hR : (cohomologyExtIso F q).hom (ULift.up y) = J.extMk s (q + 1) rfl hs := by
    rw [hy]
    exact cohomologyExtIso_hom_homologyπ F q c s hs hs1
  rw [hR, mk₀_comp_mapExactFunctor_extMk (inverseImage g R) (unitPullback g R) J I' lam hlam q s hs]
  -- the left-hand side
  have hlib := ConcreteCategory.congr_hom
    (cohomologyPullback_resolutionLift g R J I' lam hlam q) (KY.homologyπ q c)
  let φπ := (NatTrans.mapHomologicalComplex (sectionsPullback g R) (ComplexShape.up ℕ)).app
    J.cocomplex
  let φl := ((sections Z R).mapHomologicalComplex (ComplexShape.up ℕ)).map lam
  let c₂ := HomologicalComplex.cyclesMap φl q (HomologicalComplex.cyclesMap φπ q c)
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φπ q) c
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φl q)
    (HomologicalComplex.cyclesMap φπ q c)
  simp only [ConcreteCategory.comp_apply] at h1 h2
  have hcP : (cohomologyPullback g R q).app F y =
      (I'.isoRightDerivedObj (sections Z R) q).inv (KZ.homologyπ q c₂) := by
    rw [hy]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hlib
    erw [hlib]
    change (I'.isoRightDerivedObj (sections Z R) q).inv (HomologicalComplex.homologyMap φl q
      (HomologicalComplex.homologyMap φπ q (KY.homologyπ q c))) = _
    erw [h1, h2]
  have hsc₂ : ((sectionsAdj Z R).homEquiv _ _
      (unitPullback g R ≫ (inverseImage g R).map s ≫ lam.f q)).hom 1 = KZ.iCycles q c₂ := by
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right, homEquiv_unitPullback_comp]
    have h3 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φπ q) c
    have h4 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φl q)
      (HomologicalComplex.cyclesMap φπ q c)
    simp only [ConcreteCategory.comp_apply] at h3 h4
    change (sections Z R).map (lam.f q) ((sectionsPullback g R).app _
      (((sectionsAdj Y R).homEquiv _ _ s).hom 1)) = _
    rw [hs1, h4]
    erw [h3]
    rfl
  rw [hcP]
  exact cohomologyExtIso_hom_homologyπ ((inverseImage g R).obj F) q c₂ _ _ hsc₂

end Square

end Langlands.Geometry.EtaleCohomologyExt

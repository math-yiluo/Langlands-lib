import WeilConjectures.TraceFormula.BorelMoore
import WeilConjectures.TraceFormula.CompactPullback
import WeilConjectures.TraceFormula.ShriekTrace
import WeilConjectures.TraceFormula.Specialization.NearbyCompactSupportExchange
import WeilConjectures.CategoryTheory.Adjunction.ConjugateHomEquiv
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.CompConjugate
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback
import WeilConjectures.CategoryTheory.DerivedCategory.DerivedAdjunctionMapDerived

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing

universe u

set_option autoImplicit false
set_option maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private theorem map_comp_compare {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B P : C} {Q Q' : D}
    (a : A ⟶ B) (b : B ⟶ P) (d d' : F.obj P ⟶ Q') (i : Q' ⟶ Q)
    {p : F.obj A ⟶ Q'} {q : G.obj B ⟶ Q}
    (hp : p = F.map a ≫ F.map b ≫ d)
    (hq : q = G.map b ≫ e.inv.app P ≫ d' ≫ i) (hd : d' = d) :
    p ≫ i = e.hom.app A ≫ G.map a ≫ q := by
  simp only [hp, hq, hd, Category.assoc, ← e.hom.naturality_assoc, Iso.hom_inv_id_app_assoc]

section ProperComparison

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "R!" => boundedConstructibleLowerShriek ℓ
local notation "R*" => boundedConstructibleLowerStar ℓ
local notation "L*" => boundedConstructibleUpperStar Λ ℓ
local notation "c" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ
local notation "BC" => fun X ↦ BoundedConstructible (condensedRingObj Λ X)

private def lowerShriekCompOfEq (f : Y ⟶ X) (g : X ⟶ Z) {h : Y ⟶ Z} (w : f ≫ g = h) :
    R! f ⋙ R! g ≅ R! h :=
  (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g).symm ≪≫ eqToIso (by rw [w])

private theorem lowerStarCompOfEq_hom_app_compare (f : Y ⟶ X) (g : X ⟶ Z)
    {h : Y ⟶ Z} (w : f ≫ g = h) [IsProper f.left] [IsProper g.left]
    [IsProper h.left] (M : BC Y.left) :
    (boundedConstructibleLowerStarCompOfEq ℓ f g w).hom.app M =
      (R* g).map ((c f).inv.app M) ≫ (c g).inv.app ((R! f).obj M) ≫
        (show (R! g).obj ((R! f).obj M) ⟶ (R! h).obj M from
          (lowerShriekCompOfEq ℓ f g w).hom.app M) ≫ (c h).hom.app M := by
  subst h
  simpa only [boundedConstructibleLowerStarCompOfEq, lowerShriekCompOfEq, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.comp_id] using
    lowerStarComp_hom_app_eq ℓ f g M

private theorem lowerShriekCompOfEq_toPoint (f : Y ⟶ X) :
    lowerShriekCompOfEq ℓ f (toPoint X) (comp_toPoint f) =
      boundedConstructibleLowerShriekCompToPoint ℓ f :=
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward false in
/-- For proper schemes the comparison with ordinary pushforward identifies compact pullback
with the adjunction unit followed by the composition isomorphism. -/
theorem compactPullback_comp_properIso (f : Y ⟶ X) [IsProper f.left]
    [IsProper (toPoint X).left] [IsProper (toPoint Y).left] (K : BC X.left) :
    (show (R! (toPoint X)).obj K ⟶ (R! (toPoint Y)).obj ((L* f).obj K) from
      (compactPullback ℓ f).app K) ≫ (c (toPoint Y)).hom.app ((L* f).obj K) =
      (c (toPoint X)).hom.app K ≫
        (R* (toPoint X)).map ((boundedConstructibleUpperStarLowerStarAdjunction ℓ f).unit.app K) ≫
        (boundedConstructibleLowerStarCompOfEq ℓ f (toPoint X) (comp_toPoint f)).hom.app
          ((L* f).obj K) := by
  let M := (L* f).obj K
  let a := (boundedConstructibleUpperStarLowerStarAdjunction ℓ f).unit.app K
  let b := (c f).inv.app M
  let d : (R! (toPoint X)).obj ((R! f).obj M) ⟶ (R! (toPoint Y)).obj M :=
    (boundedConstructibleLowerShriekCompToPoint ℓ f).hom.app M
  let d' : (R! (toPoint X)).obj ((R! f).obj M) ⟶ (R! (toPoint Y)).obj M :=
    (lowerShriekCompOfEq ℓ f (toPoint X) (comp_toPoint f)).hom.app M
  have hd : d' = d := congrArg (fun t ↦ t.hom.app M) (lowerShriekCompOfEq_toPoint ℓ f)
  exact map_comp_compare (F := R! (toPoint X)) (G := R* (toPoint X)) (c (toPoint X))
    (A := K) (B := (R* f).obj M) (P := (R! f).obj M)
    (Q := (R* (toPoint Y)).obj M) (Q' := (R! (toPoint Y)).obj M)
    a b d d' ((c (toPoint Y)).hom.app M)
    (p := (compactPullback ℓ f).app K)
    (q := (boundedConstructibleLowerStarCompOfEq ℓ f (toPoint X) (comp_toPoint f)).hom.app M)
    (compactPullback_app ℓ f K) (lowerStarCompOfEq_hom_app_compare ℓ f (toPoint X) (comp_toPoint f) M) hd

end ProperComparison

section AmbientPullback

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "R!" => boundedConstructibleLowerShriek ℓ
local notation "R*" => boundedConstructibleLowerStar ℓ
local notation "L*" => boundedConstructibleUpperStar Λ ℓ
local notation "c" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ
local notation "BC" => fun X ↦ BoundedConstructible (condensedRingObj Λ X)
private def pullbackOfRightAdjoint {C D E : Type*} [Category C] [Category D] [Category E]
    {L : C ⥤ D} {R : D ⥤ C} {P : E ⥤ C} {U : C ⥤ E} {Q : E ⥤ D} {V : D ⥤ E}
    (a : L ⊣ R) (b : P ⊣ U) (d : Q ⊣ V) (w : P ⋙ L ≅ Q) : U ⟶ L ⋙ V :=
  (Functor.leftUnitor U).inv ≫ Functor.whiskerRight a.unit U ≫
    (Functor.associator L R U).hom ≫
    Functor.whiskerLeft L ((conjugateIsoEquiv d (b.comp a) w).inv)

private theorem homEquiv_comp_pullbackOfRightAdjoint
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L : C ⥤ D} {R : D ⥤ C} {P : E ⥤ C} {U : C ⥤ E} {Q : E ⥤ D} {V : D ⥤ E}
    (a : L ⊣ R) (b : P ⊣ U) (d : Q ⊣ V) (w : P ⋙ L ≅ Q)
    {A : E} {K : C} (x : P.obj A ⟶ K) :
    b.homEquiv A K x ≫ (pullbackOfRightAdjoint a b d w).app K =
      d.homEquiv A (L.obj K) (w.inv.app A ≫ L.map x) := by
  have h := Adjunction.homEquiv_comp_conjugateEquiv_app (b.comp a) d w.inv (L.map x)
  rw [Adjunction.comp_homEquiv] at h
  change b.homEquiv A (R.obj (L.obj K)) (a.homEquiv (P.obj A) (L.obj K) (L.map x)) ≫
      (conjugateEquiv (b.comp a) d w.inv).app (L.obj K) = _ at h
  rw [Adjunction.homEquiv_unit a, a.unit_naturality, b.homEquiv_naturality_right] at h
  simpa only [pullbackOfRightAdjoint, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.assoc, conjugateIsoEquiv_apply_inv] using h

/-- Ordinary pullback of a derived direct image, given by the unit of pullback and the
composition isomorphism of direct images. -/
def derivedPointPullback {X Y S : Scheme.{u}} (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S)
    (w : f ≫ p = q) :=
  pullbackOfRightAdjoint (derivedUpperStarLowerStarAdjunction Λ f)
    (derivedUpperStarLowerStarAdjunction Λ p) (derivedUpperStarLowerStarAdjunction Λ q)
    (leftDerivedUpperStarCompOfEq Λ w).symm

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward false in
/-- After the proper comparison, compact pullback is ordinary derived pullback on the
ambient category of complexes. -/
theorem compactPullback_comp_properIso_hom (f : Y ⟶ X) [IsProper f.left]
    [IsProper (toPoint X).left] [IsProper (toPoint Y).left] (K : BC X.left) :
    ((show (R! (toPoint X)).obj K ⟶ (R! (toPoint Y)).obj ((L* f).obj K) from
      (compactPullback ℓ f).app K) ≫ (c (toPoint Y)).hom.app ((L* f).obj K)).hom =
      (show ((R! (toPoint X)).obj K).obj ⟶ ((R* (toPoint X)).obj K).obj from
        ((c (toPoint X)).hom.app K).hom) ≫
        (derivedPointPullback ℓ f.left (toPoint X).left (toPoint Y).left
          (congrArg CommaMorphism.left (comp_toPoint f))).app K.obj := by
  have h := congrArg (fun z ↦ z.hom) (compactPullback_comp_properIso ℓ f K)
  simpa only [derivedPointPullback, pullbackOfRightAdjoint,
    ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleLowerStar_map_hom,
    Functor.leftUnitor_inv_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp,
    boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom,
    boundedConstructibleLowerStarCompOfEq_hom_app_hom,
    boundedConstructibleUpperStar_obj_obj] using! h

end AmbientPullback

section LevelwiseDerived

open Abelian DerivedCategory

universe v

variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions D]
  {L : C ⥤ D} {R : D ⥤ C} {P : E ⥤ C} {U : C ⥤ E} {Q : E ⥤ D} {V : D ⥤ E}
  [L.Additive] [R.Additive] [P.Additive] [U.Additive] [Q.Additive] [V.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  [R.PreservesKInjectiveComplexes]

local notation "c" => ComplexShape.up ℤ
local notation "res" => Functor.rightDerivedFunctorUnit

private theorem rightDerivedComp_hom_fac
    (e : R ⋙ U ≅ V) (Y : HomotopyCategory D c) :
    (res U).app ((R.mapHomotopyCategory c).obj Y) ≫
        U.rightDerivedFunctor.map ((res R).app Y) ≫
        (Functor.rightDerivedFunctorCompIso' R U e).hom.app (Qh.obj Y) =
      Qh.map ((NatTrans.mapHomotopyCategory e.hom c).app Y) ≫ (res V).app Y := by
  have h : (Functor.rightDerivedFunctorCompUnit R U).app Y ≫
      (Functor.rightDerivedFunctorCompIso' R U e).hom.app (Qh.obj Y) =
    Qh.map ((NatTrans.mapHomotopyCategory e.hom c).app Y) ≫ (res V).app Y := by
    simp [Functor.rightDerivedFunctorCompIso', Functor.rightDerivedFunctorCompIso,
      Functor.rightDerivedFunctorNatIso, Functor.rightDerivedFunctorNatTrans]
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  have hid : (Functor.mapHomotopyCategoryCompIso (Iso.refl (R ⋙ U)) c).inv.app
        ((HomotopyCategory.quotient D c).obj K) = 𝟙 _ := by
    rw [← cancel_epi ((Functor.mapHomotopyCategoryCompIso (Iso.refl (R ⋙ U)) c).hom.app
      ((HomotopyCategory.quotient D c).obj K)), Iso.hom_inv_id_app,
      Functor.mapHomotopyCategoryCompIso_refl_hom_app, Category.comp_id]
  simp only [Functor.rightDerivedFunctorCompUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, hid, Qh.map_id, Category.id_comp, Category.comp_id,
    Category.assoc] at h
  erw [Category.id_comp] at h
  exact h

private theorem levelwiseDerivedPointPullback
    (a : L ⊣ R) (b : P ⊣ U) (d : Q ⊣ V) (w : Q ≅ P ⋙ L) :
    pullbackOfRightAdjoint a.mapDerivedCategoryRightDerivedAdjunction
        b.mapDerivedCategoryRightDerivedAdjunction d.mapDerivedCategoryRightDerivedAdjunction
        (Functor.mapDerivedCategoryNatIso w ≪≫ (Functor.mapDerivedCategoryCompIso P L).symm).symm =
      Functor.rightDerivedPullback L (pullbackOfRightAdjoint a b d w.symm) := by
  let e := conjugateIsoEquiv (b.comp a) d w
  let χ := (Functor.rightDerivedFunctorCompIso' R U e).hom
  let α := pullbackOfRightAdjoint a b d w.symm
  let aD := a.mapDerivedCategoryRightDerivedAdjunction
  have he : e.hom = conjugateEquiv (b.comp a) d w.hom :=
    conjugateIsoEquiv_apply_hom (b.comp a) d w
  have hχ := Adjunction.rightDerivedFunctorCompIso'_hom_eq_conjugateEquiv a b d e w he
  apply U.rightDerivedFunctor.rightDerived_ext (res U) (HomotopyCategory.quasiIso C c)
  ext Y
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  let Y := (HomotopyCategory.quotient C c).obj K
  let Z := (L.mapHomotopyCategory c).obj Y
  let T := Qh.obj Y
  let v := L.mapDerivedCategoryFactorsh.hom.app Y
  have hη : aD.unit.app T ≫ R.rightDerivedFunctor.map v =
      Qh.map ((a.mapHomotopyCategory c).unit.app Y) ≫ (res R).app Z :=
    (a.mapHomotopyCategory c).derivedη_fac_app (HomotopyCategory.quasiIso C c)
      L.mapDerivedCategoryFactorsh.hom (res R) Y
  have hα : (NatTrans.mapHomotopyCategory α c).app Y =
      (U.mapHomotopyCategory c).map ((a.mapHomotopyCategory c).unit.app Y) ≫
        (NatTrans.mapHomotopyCategory e.hom c).app Z := by
    dsimp only [Y, Z]
    rw [Adjunction.mapHomotopyCategory_unit_app_quotient]
    simp only [NatTrans.mapHomotopyCategory_app, Functor.mapHomotopyCategory_map]
    rw [← Functor.map_comp]
    congr 1
    ext n
    simp [α, e, pullbackOfRightAdjoint, NatTrans.mapHomologicalComplex_app_f,
      HomologicalComplex.comp_f, Adjunction.mapHomologicalComplex_unit_app_f,
      Functor.mapHomologicalComplex_map_f, conjugateIsoEquiv_apply_inv,
      conjugateIsoEquiv_apply_hom]
    rfl
  change (res U).app Y ≫
    (pullbackOfRightAdjoint aD b.mapDerivedCategoryRightDerivedAdjunction
      d.mapDerivedCategoryRightDerivedAdjunction
        (Functor.mapDerivedCategoryNatIso w ≪≫ (Functor.mapDerivedCategoryCompIso P L).symm).symm
        ).app T = (res U).app Y ≫ (Functor.rightDerivedPullback L α).app T
  simp only [pullbackOfRightAdjoint, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp, conjugateIsoEquiv_apply_inv, Iso.symm_inv]
  rw [← hχ]
  change (res U).app Y ≫ U.rightDerivedFunctor.map (aD.unit.app T) ≫
      χ.app (L.mapDerivedCategory.obj T) =
    (res U).app Y ≫ (Functor.rightDerivedPullback L α).app T
  rw [← cancel_mono (V.rightDerivedFunctor.map v)]
  simp only [Category.assoc]
  change _ = (res U).app ((HomotopyCategory.quotient C c).obj K) ≫
    (Functor.rightDerivedPullback L α).app (Qh.obj ((HomotopyCategory.quotient C c).obj K)) ≫
      V.rightDerivedFunctor.map v
  rw [reassoc_of% (Functor.rightDerivedPullback_fac_app L α K)]
  change _ = Qh.map ((NatTrans.mapHomotopyCategory α c).app Y) ≫
    (res V).app Z ≫ V.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.inv.app Y) ≫
      V.rightDerivedFunctor.map v
  have hv : L.mapDerivedCategoryFactorsh.inv.app Y ≫ v = 𝟙 (Qh.obj Z) :=
    Iso.inv_hom_id_app _ _
  rw [← V.rightDerivedFunctor.map_comp, hv, V.rightDerivedFunctor.map_id]
  erw [Category.comp_id]
  rw [← χ.naturality, Functor.comp_map, ← U.rightDerivedFunctor.map_comp_assoc, hη,
    U.rightDerivedFunctor.map_comp, Category.assoc, ← reassoc_of% ((res U).naturality
      ((a.mapHomotopyCategory c).unit.app Y))]
  erw [rightDerivedComp_hom_fac e Z]
  simp only [hα, Qh.map_comp, Category.assoc]

end LevelwiseDerived

private theorem pullbackOfRightAdjoint_ofNatIsoLeft
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L L' : C ⥤ D} {R : D ⥤ C} {P P' : E ⥤ C} {U : C ⥤ E}
    {Q Q' : E ⥤ D} {V : D ⥤ E}
    (a : L ⊣ R) (b : P ⊣ U) (d : Q ⊣ V)
    (i : L' ≅ L) (j : P' ≅ P) (k : Q' ≅ Q) (w : Q ≅ P ⋙ L)
    (w' : Q' ≅ P' ⋙ L')
    (hw : ∀ A, w'.hom.app A = k.hom.app A ≫ w.hom.app A ≫
      L.map (j.inv.app A) ≫ i.inv.app (P'.obj A)) :
    pullbackOfRightAdjoint (a.ofNatIsoLeft i.symm) (b.ofNatIsoLeft j.symm)
        (d.ofNatIsoLeft k.symm) w'.symm =
      pullbackOfRightAdjoint a b d w.symm ≫ Functor.whiskerRight i.inv V := by
  ext K
  have h := homEquiv_comp_pullbackOfRightAdjoint a b d w.symm
    (A := U.obj K) (K := K) (b.counit.app K)
  have h' := homEquiv_comp_pullbackOfRightAdjoint (a.ofNatIsoLeft i.symm)
    (b.ofNatIsoLeft j.symm) (d.ofNatIsoLeft k.symm) w'.symm
    (A := U.obj K) (K := K) (j.hom.app (U.obj K) ≫ b.counit.app K)
  have h₀ : b.homEquiv (U.obj K) K (b.counit.app K) = 𝟙 _ :=
    b.right_triangle_components K
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply] at h'
  simp only [Iso.symm_inv, Iso.symm_hom, Iso.inv_hom_id_app_assoc, h₀, Category.id_comp] at h h'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app]
  rw [h, h', Adjunction.homEquiv_ofNatIsoLeft_apply, ← d.homEquiv_naturality_right]
  congr 1
  simp only [Iso.symm_hom, hw, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [← i.inv.naturality, ← L.map_comp_assoc, Iso.inv_hom_id_app_assoc]

section PointPullback

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f*" => upperStar Λ
local notation "adj" => upperStarLowerStarAdjunction Λ
local notation "i" => CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory Λ
local instance pointPullbackHasDerived (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1}
      (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian _

/-- Ordinary pullback of a direct image of modules, obtained by adjunction and composition
of inverse images. -/
def pointPullback {X Y S : Scheme.{u}} (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S)
    (w : f ≫ p = q) : lowerStar Λ p ⟶ f* f ⋙ lowerStar Λ q :=
  pullbackOfRightAdjoint (adj f) (adj p) (adj q)
    (Eq.rec (motive := fun q _ ↦ f* q ≅ f* p ⋙ f* f) (upperStarComp Λ f p) w).symm

/-- On modules, pullback of a direct image is the unit followed by composition of direct images. -/
theorem pointPullback_app {X Y S : Scheme.{u}}
    (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    (pointPullback ℓ f p q w).app M =
      (lowerStar Λ p).map ((adj f).unit.app M) ≫
        (lowerStarComp Λ f p).hom.app ((f* f).obj M) ≫
          (lowerStarCongr Λ w).hom.app ((f* f).obj M) := by
  subst q
  simp only [pointPullback, pullbackOfRightAdjoint, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp]
  rw [conjugateIsoEquiv_iso_symm,
    CondensedRing.conjugateIsoEquiv_upperStarComp, Iso.symm_inv]
  change _ = _ ≫ _ ≫ 𝟙 _
  simp only [Category.comp_id]

/-- Ordinary derived pullback is computed by deriving the pullback of direct images and
using the canonical comparison of total and termwise inverse image. -/
theorem derivedPointPullback_eq_rightDerivedPullback {X Y S : Scheme.{u}}
    (f : Y ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ p = q) :
    derivedPointPullback ℓ f p q w =
      Functor.rightDerivedPullback.{_, _, _, _, _, _, u + 1, u + 1, u + 1}
          (f* f) (pointPullback ℓ f p q w) ≫
        Functor.whiskerRight (i f).inv
          (Functor.rightDerivedFunctor.{_, _, _, _, u + 1, u + 1} (lowerStar Λ q)) := by
  subst q
  let e := upperStarComp Λ f p
  let eD := Functor.mapDerivedCategoryNatIso e ≪≫
    (Functor.mapDerivedCategoryCompIso (f* p) (f* f)).symm
  let : (lowerStar Λ f).PreservesKInjectiveComplexes :=
    (adj f).preservesKInjectiveComplexes
  have h := pullbackOfRightAdjoint_ofNatIsoLeft
    (adj f).mapDerivedCategoryRightDerivedAdjunction
    (adj p).mapDerivedCategoryRightDerivedAdjunction
    (adj (f ≫ p)).mapDerivedCategoryRightDerivedAdjunction
    (i f) (i p) (i (f ≫ p)) eD (leftDerivedUpperStarComp Λ f p) (by
      intro A
      simp only [leftDerivedUpperStarComp_eq_leftDerivedFunctorFactorIso,
        Functor.leftDerivedFunctorNatIso, Functor.leftDerivedFunctorCompIso, eD, e,
        CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory, Iso.trans_hom, NatTrans.comp_app,
        Category.assoc, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.inv_hom_id_app_assoc])
  simp only [CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory,
    ← Adjunction.derivedAdjunction_eq_ofNatIsoLeft] at h
  erw [levelwiseDerivedPointPullback (adj f) (adj p) (adj (f ≫ p)) e] at h
  exact h

end PointPullback

end Langlands.Geometry.LambdaAdicWeilSheaf

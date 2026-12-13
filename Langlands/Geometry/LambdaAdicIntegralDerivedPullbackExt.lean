import Langlands.Geometry.LambdaAdicIntegralCohomologyExt
import Langlands.Geometry.LambdaAdicDerivedPullbackCoherence
import Langlands.Tactic.ExactOpaque
import Langlands.Tactic.OpaqueElaboration
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeTransition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
import WeilConjectures.CategoryTheory.DerivedCategory.Shift.ExactFunctor
import WeilConjectures.CategoryTheory.Shift.RestrictFullyFaithful
import WeilConjectures.SixFunctors.NearbyCycles.HomComp

/-!
# Pullback on the derived Hom description of integral cohomology
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Abelian Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

attribute [local instance 30000] cohomologyPullbackReductionDerived

section Regular

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "U" Z => Mod.regular (ProEtale.condensedRingObj Λ Z)
local notation "L" f => Functor.leftDerivedFunctor (upperStar Λ f)

theorem upperStarRegularIso_hom_eq_objRegularIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (upperStarRegularIso Λ f).hom = (upperStarObjRegularIso Λ f).hom := by
  apply Mod.hom_ext
  apply (cancel_epi (upperStarUnitHom Λ f (U X))).1
  rw [extendUnitHom_upperStarObjRegularIso_hom]
  simp only [upperStarRegularIso, upperStarIsoNormalizedUpperStar, Iso.trans_hom,
    Mod.comp_hom', Iso.app_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Mod.extendUnitHom_extendScalarsIsoComapInv_hom_app_assoc,
    normalizedUpperStarRegularIso_hom_hom]

private theorem single_regular_comp {A B C A' B' C' : Type*}
    [Category A] [Category B] [Category C] [Category A'] [Category B'] [Category C']
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} {F' : A' ⥤ B'} {G' : B' ⥤ C'} {H' : A' ⥤ C'}
    {S : A ⥤ A'} {T : B ⥤ B'} {V : C ⥤ C'}
    (α : H ⟶ F ⋙ G) (β : H' ⟶ F' ⋙ G') (δF : S ⋙ F' ⟶ F ⋙ T)
    (δG : T ⋙ G' ⟶ G ⋙ V) (δH : S ⋙ H' ⟶ H ⋙ V)
    {a : A} {b : B} {c : C} (e : F.obj a ⟶ b) (f : G.obj b ⟶ c)
    (p : H.obj a ⟶ c)
    (h : α.app a ≫ G.map e ≫ f = p)
    (hδ : δH.app a ≫ V.map (α.app a) =
      β.app (S.obj a) ≫ G'.map (δF.app a) ≫ δG.app (F.obj a)) :
    β.app (S.obj a) ≫ G'.map (δF.app a ≫ T.map e) ≫ δG.app b ≫ V.map f =
      δH.app a ≫ V.map p := by
  have hn := δG.naturality e
  simp only [Functor.comp_map] at hn
  rw [G'.map_comp, Category.assoc, reassoc_of% hn, ← reassoc_of% hδ,
    ← V.map_comp, ← V.map_comp, h]

private theorem derivedUpperStarRegularSingleIso_hom {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (derivedUpperStarRegularSingleIso Λ f).hom =
      (Functor.singleFunctorCompLeftDerivedFunctorIso (upperStar Λ f)).hom.app (U X) ≫
        (DerivedCategory.singleFunctor _ 0).map (upperStarRegularIso Λ f).hom := by
  simp only [derivedUpperStarRegularSingleIso, Functor.singleFunctorCompLeftDerivedFunctorIso,
    leftDerivedUpperStarIsoMapDerivedCategory, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.mapIso_hom, Category.assoc]

set_option maxHeartbeats 800000 in
/-- The identification of the pulled-back regular module in degree zero respects composition. -/
theorem derivedUpperStarRegularSingleIso_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    (leftDerivedUpperStarComp Λ g f).hom.app ((DerivedCategory.singleFunctor _ 0).obj (U X)) ≫
        (L g).map (derivedUpperStarRegularSingleIso Λ f).hom ≫
        (derivedUpperStarRegularSingleIso Λ g).hom =
      (derivedUpperStarRegularSingleIso Λ (g ≫ f)).hom := by
  have hu : (upperStarComp Λ g f).hom.app (U X) ≫
      (upperStar Λ g).map (upperStarRegularIso Λ f).hom ≫ (upperStarRegularIso Λ g).hom =
      (upperStarRegularIso Λ (g ≫ f)).hom := by
    simp only [upperStarRegularIso_hom_eq_objRegularIso]
    exact upperStarObjRegularIso_comp Λ g f
  have hs := singleComparison_respectsComposition Λ g f (U X)
  have h := single_regular_comp (upperStarComp Λ g f).hom (leftDerivedUpperStarComp Λ g f).hom
    (Functor.singleFunctorCompLeftDerivedFunctorIso (upperStar Λ f)).hom
    (Functor.singleFunctorCompLeftDerivedFunctorIso (upperStar Λ g)).hom
    (Functor.singleFunctorCompLeftDerivedFunctorIso (upperStar Λ (g ≫ f))).hom
      _ _ _ hu hs
  simp only [derivedUpperStarRegularSingleIso_hom]
  exact h

set_option maxHeartbeats 600000 in
private theorem commShift_leftDerivedUpperStarComp_hom {X Y Z : Scheme.{u}} (g : Z ⟶ Y)
    (f : Y ⟶ X) : NatTrans.CommShift (leftDerivedUpperStarComp Λ g f).hom ℤ := by
  let F := upperStar Λ f
  let G := upperStar Λ g
  let H := upperStar Λ (g ≫ f)
  let _ : F.leftDerivedFunctor.CommShift ℤ :=
    Functor.CommShift.ofIso F.leftDerivedFunctorIsoMapDerivedCategory.symm ℤ
  let _ : G.leftDerivedFunctor.CommShift ℤ :=
    Functor.CommShift.ofIso G.leftDerivedFunctorIsoMapDerivedCategory.symm ℤ
  let _ : H.leftDerivedFunctor.CommShift ℤ :=
    Functor.CommShift.ofIso H.leftDerivedFunctorIsoMapDerivedCategory.symm ℤ
  have : NatTrans.CommShift F.leftDerivedFunctorIsoMapDerivedCategory.symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ _
  have : NatTrans.CommShift G.leftDerivedFunctorIsoMapDerivedCategory.symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ _
  have : NatTrans.CommShift H.leftDerivedFunctorIsoMapDerivedCategory.symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ _
  have : NatTrans.CommShift H.leftDerivedFunctorIsoMapDerivedCategory.hom ℤ :=
    NatTrans.CommShift.of_iso_inv H.leftDerivedFunctorIsoMapDerivedCategory.symm ℤ
  change NatTrans.CommShift
    ((H.leftDerivedFunctorIsoMapDerivedCategory ≪≫
      Functor.mapDerivedCategoryNatIso (upperStarComp Λ g f) ≪≫
      (F ⋙ G).leftDerivedFunctorIsoMapDerivedCategory.symm) ≪≫
      ((F ⋙ G).leftDerivedFunctorIsoMapDerivedCategory ≪≫ (F.mapDerivedCategoryCompIso G).symm ≪≫
        Functor.isoWhiskerRight F.leftDerivedFunctorIsoMapDerivedCategory.symm G.mapDerivedCategory ≪≫
        Functor.isoWhiskerLeft F.leftDerivedFunctor G.leftDerivedFunctorIsoMapDerivedCategory.symm)).hom ℤ
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.trans_hom]
  infer_instance

end Regular

section AdjunctionShift

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ]
  {F : A ⥤ B} {G : B ⥤ A} {L : B ⥤ C} {R : C ⥤ B} {P : A ⥤ C} {Q : C ⥤ A}
  [F.CommShift ℤ] [G.CommShift ℤ] [L.CommShift ℤ] [R.CommShift ℤ] [P.CommShift ℤ] [Q.CommShift ℤ]
  (adjF : F ⊣ G) (adjL : L ⊣ R) (adjP : P ⊣ Q)
  [adjF.CommShift ℤ] [adjL.CommShift ℤ] [adjP.CommShift ℤ]

private theorem transpose_pullback_shift (i : ℤ) {a b : B} {c : C}
    (x : a ⟶ b⟦i⟧) (y : L.obj b ⟶ c) :
    adjL.homEquiv a (c⟦i⟧) (L.map x ≫ (L.commShiftIso i).hom.app b ≫
      (shiftFunctor C i).map y) ≫ (R.commShiftIso i).hom.app c =
    x ≫ (shiftFunctor B i).map (adjL.unit.app b ≫ R.map y) := by
  have h := adjL.unit_app_commShiftIso_hom_app ℤ i b
  simp only [Functor.commShiftIso_comp_hom_app] at h
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc,
    Adjunction.unit_naturality_assoc, Functor.commShiftIso_hom_naturality]
  simpa only [Category.assoc] using
    (congrArg (fun t ↦ x ≫ t ≫ (shiftFunctor B i).map (R.map y)) h)

omit [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ]
  [F.CommShift ℤ] [G.CommShift ℤ] [L.CommShift ℤ] [R.CommShift ℤ] [P.CommShift ℤ] [Q.CommShift ℤ]
  [adjF.CommShift ℤ] [adjL.CommShift ℤ] [adjP.CommShift ℤ] in
private theorem transpose_conjugate (e : P ⟶ F ⋙ L) {a : A} {c : C}
    (x : (F ⋙ L).obj a ⟶ c) :
    adjP.homEquiv a c (e.app a ≫ x) =
      (adjF.comp adjL).homEquiv a c x ≫ (conjugateEquiv (adjF.comp adjL) adjP e).app c := by
  let τ := conjugateEquiv (adjF.comp adjL) adjP e
  have h₁ := unit_conjugateEquiv (adjF.comp adjL) adjP e a
  have h₂ := τ.naturality x
  change (adjF.comp adjL).unit.app a ≫ τ.app ((F ⋙ L).obj a) = _ at h₁
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  change _ = _ ≫ _ ≫ τ.app _
  rw [h₂, ← reassoc_of% h₁]
  rfl

private theorem transpose_comp_pullback_shift (e : P ⟶ F ⋙ L)
    [NatTrans.CommShift e ℤ] (i : ℤ) {a : A} {b : B} {c : C}
    (x : F.obj a ⟶ b⟦i⟧) (y : L.obj b ⟶ c) :
    adjP.homEquiv a (c⟦i⟧) (e.app a ≫ L.map x ≫ (L.commShiftIso i).hom.app b ≫
        (shiftFunctor C i).map y) ≫ (Q.commShiftIso i).hom.app c =
      (adjF.homEquiv a (b⟦i⟧) x ≫ (G.commShiftIso i).hom.app b) ≫
        (shiftFunctor A i).map (G.map (adjL.unit.app b ≫ R.map y) ≫
          (conjugateEquiv (adjF.comp adjL) adjP e).app c) := by
  let τ := conjugateEquiv (adjF.comp adjL) adjP e
  let t := L.map x ≫ (L.commShiftIso i).hom.app b ≫ (shiftFunctor C i).map y
  let m := adjL.unit.app b ≫ R.map y
  let _ : NatTrans.CommShift τ ℤ := inferInstance
  change adjP.homEquiv a _ (e.app a ≫ t) ≫ _ = _ ≫ (shiftFunctor A i).map (G.map m ≫ τ.app c)
  rw [transpose_conjugate adjF adjL adjP e]
  change ((adjF.comp adjL).homEquiv a _ t ≫ τ.app (c⟦i⟧)) ≫ _ = _
  rw [Category.assoc, ← NatTrans.shift_app_comm τ i c,
    Functor.commShiftIso_comp_hom_app]
  simp only [Adjunction.comp_homEquiv, Category.assoc]
  change adjF.homEquiv a _ (adjL.homEquiv _ _ t) ≫ G.map ((R.commShiftIso i).hom.app c) ≫ _ = _
  rw [← reassoc_of% (adjF.homEquiv_naturality_right (adjL.homEquiv _ _ t)
    ((R.commShiftIso i).hom.app c))]
  have hl := transpose_pullback_shift adjL i x y
  change adjL.homEquiv _ _ t ≫ _ = x ≫ (shiftFunctor B i).map m at hl
  rw [hl, adjF.homEquiv_naturality_right]
  simp only [Category.assoc, Functor.commShiftIso_hom_naturality_assoc, Functor.map_comp]

end AdjunctionShift

section ExactInverseImage

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasExt A] [HasExt B] [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
  {L : DerivedCategory A ⥤ DerivedCategory B} [L.CommShift ℤ]
  (δ : L ≅ F.mapDerivedCategory) [NatTrans.CommShift δ.hom ℤ]

private theorem mapExactFunctor_hom_via {M N : A} {q : ℕ} (x : Ext M N q) :
    (x.mapExactFunctor F).hom =
      ((F.mapDerivedCategorySingleFunctor 0).inv.app M ≫
        δ.inv.app ((DerivedCategory.singleFunctor A 0).obj M)) ≫
      L.map x.hom ≫ (L.commShiftIso (q : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj N) ≫
      (shiftFunctor _ (q : ℤ)).map (δ.hom.app ((DerivedCategory.singleFunctor A 0).obj N) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app N) := by
  have hs := NatTrans.shift_app_comm δ.hom (q : ℤ) ((DerivedCategory.singleFunctor A 0).obj N)
  have hn := δ.hom.naturality x.hom
  simp only [Ext.mapExactFunctor_hom, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hs, reassoc_of% hn, Iso.inv_hom_id_app_assoc]

private theorem mapExtComp_comp_mk₀_hom_via {M N : A} {M' N' : B} {q : ℕ}
    (e : F.obj M ≅ M') (d : F.obj N ⟶ N') (x : Ext M N q) :
    ((F.mapExtComp e.inv N q x).comp (Ext.mk₀ d) (add_zero q)).hom =
      (δ.app ((DerivedCategory.singleFunctor A 0).obj M) ≪≫
        (F.mapDerivedCategorySingleFunctor 0).app M ≪≫ (DerivedCategory.singleFunctor B 0).mapIso e).inv ≫
      L.map x.hom ≫ (L.commShiftIso (q : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj N) ≫
      (shiftFunctor _ (q : ℤ)).map
        (((Functor.isoWhiskerLeft (DerivedCategory.singleFunctor A 0) δ ≪≫
            F.mapDerivedCategorySingleFunctor 0).hom.app N) ≫ (DerivedCategory.singleFunctor B 0).map d) := by
  simp only [Functor.mapExtComp_apply, Ext.comp_hom, Ext.mk₀_hom,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, mapExactFunctor_hom_via F δ,
    Iso.trans_inv, Iso.trans_hom, Iso.app_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc]

end ExactInverseImage

section Geometric

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "ModAt" Z => Mod (Sheaf (Scheme.ProEt.topology Z) _) (ProEtale.condensedRingObj Λ Z)
local notation "U" Z => Mod.regular (ProEtale.condensedRingObj Λ Z)
local notation "S" Z => DerivedCategory.singleFunctor (ModAt Z) 0
local notation "L" f => Functor.leftDerivedFunctor (upperStar Λ f)
local notation "R" f => Functor.rightDerivedFunctor (lowerStar Λ f)
local notation "J" f => derivedUpperStarLowerStarAdjunction Λ f
local notation "e" f => derivedUpperStarRegularSingleIso Λ f

private theorem derivedUpperStarRegularSingleIso_compOfEq {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h) :
    (leftDerivedUpperStarCompOfEq Λ w).hom.app ((S X).obj (U X)) ≫
        (L g).map (e f).hom ≫ (e g).hom = (e h).hom := by
  subst h
  exact derivedUpperStarRegularSingleIso_comp Λ g f

private theorem commShift_leftDerivedUpperStarCompOfEq_hom {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h) :
    NatTrans.CommShift (leftDerivedUpperStarCompOfEq Λ w).hom ℤ := by
  subst h
  exact commShift_leftDerivedUpperStarComp_hom Λ g f

private theorem rightDerivedLowerStarCompOfEq_hom_app {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h)
    (D : DerivedCategory.{u + 1} (ModAt Z)) :
    (rightDerivedLowerStarComp Λ g f).hom.app D ≫
        (eqToIso (congrArg (fun t ↦ R t) w)).hom.app D =
    (conjugateEquiv ((J f).comp (J g)) (J h) (leftDerivedUpperStarCompOfEq Λ w).hom).app D := by
  subst h
  simp [rightDerivedLowerStarComp, leftDerivedUpperStarCompOfEq, conjugateIsoEquiv]

set_option maxHeartbeats 900000 in
private theorem transpose_regular_pullback_shift {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt Y)} {D' : DerivedCategory.{u + 1} (ModAt Z)}
    (c : (L g).obj D ⟶ D') (x : (S Y).obj (U Y) ⟶ D⟦i⟧) :
    (J h).homEquiv _ _
        ((e h).hom ≫ (e g).inv ≫ (L g).map x ≫ ((L g).commShiftIso i).hom.app D ≫ c⟦i⟧') ≫
        ((R h).commShiftIso i).hom.app D' =
      ((J f).homEquiv _ _ ((e f).hom ≫ x) ≫ ((R f).commShiftIso i).hom.app D) ≫
        (shiftFunctor _ i).map
          ((R f).map ((J g).unit.app D ≫ (R g).map c) ≫
            (rightDerivedLowerStarComp Λ g f).hom.app D' ≫
            (eqToIso (congrArg (fun t ↦ R t) w)).hom.app D') := by
  have := commShift_leftDerivedUpperStarCompOfEq_hom Λ g f w
  have ht := transpose_comp_pullback_shift (J f) (J g) (J h)
    (leftDerivedUpperStarCompOfEq Λ w).hom i ((e f).hom ≫ x) c
  have he := derivedUpperStarRegularSingleIso_compOfEq Λ g f w
  rw [← rightDerivedLowerStarCompOfEq_hom_app Λ g f w] at ht
  rw [← he]
  simpa only [Functor.map_comp, Iso.hom_inv_id_assoc, Category.assoc] using ht

private theorem projectiveSingleHomologyAddEquiv_of_comp {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (T : C) [Projective T] (i : ℤ)
    {D D' : DerivedCategory C} (d : D ⟶ D')
    (x : (DerivedCategory.singleFunctor C 0).obj T ⟶ D⟦i⟧)
    {y : (DerivedCategory.singleFunctor C 0).obj T ⟶ D'⟦i⟧} (h : y = x ≫ d⟦i⟧') :
    projectiveSingleHomologyAddEquiv T i D' y =
      projectiveSingleHomologyAddEquiv T i D x ≫ (DerivedCategory.homologyFunctor C i).map d := by
  subst y
  exact projectiveSingleHomologyAddEquiv_naturality T i d x

private def pullbackRegularHom {X Y : Scheme.{u}} (f : Y ⟶ X) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X)} {D' : DerivedCategory.{u + 1} (ModAt Y)}
    (c : (L f).obj D ⟶ D') (x : (S X).obj (U X) ⟶ D⟦i⟧) :
    (S Y).obj (U Y) ⟶ D'⟦i⟧ :=
  (e f).inv ≫ (L f).map x ≫ ((L f).commShiftIso i).hom.app D ≫ c⟦i⟧'

private def homologyOfRegularHom {X Y : Scheme.{u}} (f : Y ⟶ X) [Projective (U X)] (i : ℤ)
    (D : DerivedCategory.{u + 1} (ModAt Y)) (x : (S Y).obj (U Y) ⟶ D⟦i⟧) :
    (U X) ⟶ (DerivedCategory.homologyFunctor _ i).obj ((R f).obj D) :=
  projectiveSingleHomologyAddEquiv (U X) i ((R f).obj D)
    ((J f).homEquiv _ _ ((e f).hom ≫ x) ≫ ((R f).commShiftIso i).hom.app D)

set_option maxHeartbeats 60000 in
private theorem regular_homology_pullback_shift {X Y Z : Scheme.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h) [Projective (U X)] (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt Y)} {D' : DerivedCategory.{u + 1} (ModAt Z)}
    (c : (L g).obj D ⟶ D') (x : (S Y).obj (U Y) ⟶ D⟦i⟧)
    (p : (R f).obj D ⟶ (R h).obj D')
    (hp : p = (R f).map ((J g).unit.app D ≫ (R g).map c) ≫
      (rightDerivedLowerStarComp Λ g f).hom.app D' ≫
      (eqToIso (congrArg (fun t ↦ R t) w)).hom.app D') :
    homologyOfRegularHom Λ h i D' (pullbackRegularHom Λ g i c x) =
      homologyOfRegularHom Λ f i D x ≫ (DerivedCategory.homologyFunctor _ i).map p := by
  subst p
  have hm := transpose_regular_pullback_shift Λ g f w i c x
  let d := (R f).map ((J g).unit.app D ≫ (R g).map c) ≫
    (rightDerivedLowerStarComp Λ g f).hom.app D' ≫
    (eqToIso (congrArg (fun t ↦ R t) w)).hom.app D'
  exact projectiveSingleHomologyAddEquiv_of_comp (C := ModAt X) (U X) i d _ hm

end Geometric

section Integral

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage
private abbrev IntegralModAt (Z : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (ProEtale.condensedRingObj Λ₀ Z)
local notation "ModAt" Z => IntegralModAt P Z
local notation "U" Z => Mod.regular (ProEtale.condensedRingObj Λ₀ Z)
local notation "S" Z => DerivedCategory.singleFunctor (ModAt Z) 0
local notation "L" f => Functor.leftDerivedFunctor (upperStar Λ₀ f)
local notation "R" f => Functor.rightDerivedFunctor (lowerStar Λ₀ f)
local notation "J" f => derivedUpperStarLowerStarAdjunction Λ₀ f
local notation "e" f => derivedUpperStarRegularSingleIso Λ₀ f
set_option quotPrecheck false in
local notation "s" => (point Ω).left
local instance integralPointUnitProjective : Projective (U s) :=
  ProEtale.projective_regular_of_isSepClosed (k := Ω) _

private theorem integralDerivedHomCohomologyEquiv_apply (X : SeparatedFiniteType Ω)
    (i : ℤ) (D : DerivedCategory.{u + 1} (ModAt X.base.left))
    (x : (S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) :
    integralDerivedHomCohomologyEquiv P X i D x = homologyOfRegularHom Λ₀ (toPoint X.base).left i D x := by
  exact_opaque_unfolding [homologyOfRegularHom, integralDerivedHomCohomologyEquiv,
    Langlands.Geometry.LambdaAdicRealization.adjointShiftAddEquiv,
    Langlands.Geometry.LambdaAdicRealization.precompIsoAddEquiv,
    Langlands.Geometry.LambdaAdicRealization.postcompIsoAddEquiv]
    [projectiveSingleHomologyAddEquiv, derivedUpperStarRegularSingleIso,
      derivedUpperStarLowerStarAdjunction] rfl

omit [IsSepClosed Ω] in
private theorem integralPushforwardPullback_apply {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X.base.left)}
    {D' : DerivedCategory.{u + 1} (ModAt Y.base.left)}
    (c : (L g.left).obj D ⟶ D') (x : (integralPushforwardCohomology P X i).obj D) :
    integralPushforwardPullback P g c i x =
      x ≫ (DerivedCategory.homologyFunctor _ i).map (derivedPushforwardPullbackOver Λ₀ g c) := by
  rfl

private theorem derivedPushforwardPullbackOver_eq_comp {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base)
    {D : DerivedCategory.{u + 1} (ModAt X.base.left)}
    {D' : DerivedCategory.{u + 1} (ModAt Y.base.left)}
    (c : (L g.left).obj D ⟶ D') :
    derivedPushforwardPullbackOver Λ₀ g c =
      (R (toPoint X.base).left).map ((J g.left).unit.app D ≫ (R g.left).map c) ≫
        (rightDerivedLowerStarComp Λ₀ g.left (toPoint X.base).left).hom.app D' ≫
        (eqToIso (congrArg (fun t ↦ R t) (left_comp_toPoint_left g))).hom.app D' := by
  exact_opaque_unfolding [derivedPushforwardPullbackOver]
    [derivedUpperStarLowerStarAdjunction, rightDerivedLowerStarComp, eqToIso] rfl

/-- Pullback of a morphism from the regular module to a shifted integral complex,
followed by a morphism of the pulled-back coefficient complex. -/
abbrev integralDerivedHomPullback {X Y : Scheme.{u}} (f : Y ⟶ X) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X)} {D' : DerivedCategory.{u + 1} (ModAt Y)}
    (c : (L f).obj D ⟶ D') (x : (S X).obj (U X) ⟶ D⟦i⟧) :
    (S Y).obj (U Y) ⟶ D'⟦i⟧ :=
  pullbackRegularHom Λ₀ f i c x

private theorem postcomp_eq_of_eq {C : Type*} [Category C] {A B D : C}
    {x y : A ⟶ B} (h : x = y) (m : B ⟶ D) : x ≫ m = y ≫ m :=
  congrArg (· ≫ m) h

private theorem integralPushforwardPullback_apply_regularHom {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X.base.left)}
    {D' : DerivedCategory.{u + 1} (ModAt Y.base.left)}
    (c : (L g.left).obj D ⟶ D') (x : (S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) :
    integralPushforwardPullback P g c i (integralDerivedHomCohomologyEquiv P X i D x) =
      homologyOfRegularHom Λ₀ (toPoint X.base).left i D x ≫
        (DerivedCategory.homologyFunctor (ModAt s) i).map (derivedPushforwardPullbackOver Λ₀ g c) := by
  let a := (toPoint X.base).left
  let H := DerivedCategory.homologyFunctor (ModAt s) i
  let m := H.map (derivedPushforwardPullbackOver Λ₀ g c)
  have hv := integralDerivedHomCohomologyEquiv_apply P X i D x
  have hw := integralPushforwardPullback_apply P g i c (integralDerivedHomCohomologyEquiv P X i D x)
  have hw' := postcomp_eq_of_eq (C := ModAt s) (A := U s) (B := H.obj ((R a).obj D)) hv m
  exact hw.trans hw'

private theorem homologyOfRegularHom_integralPullback {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X.base.left)}
    {D' : DerivedCategory.{u + 1} (ModAt Y.base.left)}
    (c : (L g.left).obj D ⟶ D') (x : (S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) :
    homologyOfRegularHom Λ₀ (toPoint Y.base).left i D' (integralDerivedHomPullback P g.left i c x) =
      homologyOfRegularHom Λ₀ (toPoint X.base).left i D x ≫
        (DerivedCategory.homologyFunctor (ModAt s) i).map (derivedPushforwardPullbackOver Λ₀ g c) := by
  have h := regular_homology_pullback_shift Λ₀ g.left (toPoint X.base).left
    (left_comp_toPoint_left g) i c x
    (derivedPushforwardPullbackOver Λ₀ g c) (derivedPushforwardPullbackOver_eq_comp P g c)
  exact h

/-- The derived Hom description of integral cohomology carries inverse image and a
coefficient morphism to pullback on the cohomology of the direct image. -/
theorem integralDerivedHomCohomologyEquiv_pullback {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (i : ℤ)
    {D : DerivedCategory.{u + 1} (ModAt X.base.left)}
    {D' : DerivedCategory.{u + 1} (ModAt Y.base.left)}
    (c : (L g.left).obj D ⟶ D') (x : (S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) :
    integralDerivedHomCohomologyEquiv P Y i D' (integralDerivedHomPullback P g.left i c x) =
      integralPushforwardPullback P g c i (integralDerivedHomCohomologyEquiv P X i D x) := by
  let y := integralDerivedHomPullback P g.left i c x
  have hu := integralDerivedHomCohomologyEquiv_apply P Y i D' y
  have h := homologyOfRegularHom_integralPullback P g i c x
  exact hu.trans (h.trans (integralPushforwardPullback_apply_regularHom P g i c x).symm)

set_option maxHeartbeats 60000 in
private theorem integralExtPullback_hom {X Y : Scheme.{u}} (f : Y ⟶ X) (q : ℕ)
    {N : ModAt X} {N' : ModAt Y} (d : (upperStar Λ₀ f).obj N ⟶ N') (x : Ext (U X) N q) :
    (((upperStar Λ₀ f).mapExtComp (upperStarRegularIso Λ₀ f).inv N q x).comp
        (Ext.mk₀ d) (add_zero q)).hom =
      (e f).inv ≫ (L f).map x.hom ≫ ((L f).commShiftIso (q : ℤ)).hom.app ((S X).obj N) ≫
        (shiftFunctor _ (q : ℤ)).map ((singleUpperStarIso P f).hom.app N ≫ (S Y).map d) := by
  let δ := leftDerivedUpperStarIsoMapDerivedCategory Λ₀ f
  have : NatTrans.CommShift δ.inv ℤ := Functor.CommShift.ofIso_compatibility δ.symm ℤ
  have : NatTrans.CommShift δ.hom ℤ := NatTrans.CommShift.of_iso_inv δ.symm ℤ
  have hx := mapExtComp_comp_mk₀_hom_via (upperStar Λ₀ f) δ (upperStarRegularIso Λ₀ f) d x
  exact_opaque_unfolding [derivedUpperStarRegularSingleIso, singleUpperStarIso]
    [leftDerivedUpperStarIsoMapDerivedCategory, Functor.mapDerivedCategorySingleFunctor,
      upperStarRegularIso, Functor.commShiftIso] hx

set_option maxHeartbeats 60000 in
/-- The Ext description of the cohomology of a coefficient module in degree zero
intertwines pullback with exact inverse image and postcomposition on Ext. -/
theorem integralPushforwardCohomologyExtEquiv_pullback {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (q : ℕ)
    {N : ModAt X.base.left} {N' : ModAt Y.base.left} (d : (upperStar Λ₀ g.left).obj N ⟶ N')
    (x : ((S X.base.left) ⋙ integralPushforwardCohomology P X q).obj N) :
    integralPushforwardCohomologyExtEquiv P Y q N'
        (integralPushforwardPullback P g
          ((singleUpperStarIso P g.left).hom.app N ≫ (S Y.base.left).map d) q x) =
      (((upperStar Λ₀ g.left).mapExtComp (upperStarRegularIso Λ₀ g.left).inv N q
        (integralPushforwardCohomologyExtEquiv P X q N x)).comp (Ext.mk₀ d) (add_zero q)) := by
  let θ := integralDerivedHomCohomologyEquiv P X (q : ℤ) ((S X.base.left).obj N)
  let θ' := integralDerivedHomCohomologyEquiv P Y (q : ℤ) ((S Y.base.left).obj N')
  let c := (singleUpperStarIso P g.left).hom.app N ≫ (S Y.base.left).map d
  let pull := integralPushforwardPullback P g c (q : ℤ)
  let v := integralPushforwardCohomologyExtEquiv P X q N x
  apply Ext.ext
  have hX : v.hom = θ.symm x := integralPushforwardCohomologyExtEquiv_hom P X q N x
  have hY := integralPushforwardCohomologyExtEquiv_hom P Y q N' (pull x)
  have hx := integralExtPullback_hom P g.left q d v
  have hD := congrArg (fun t ↦ (e g.left).inv ≫ (L g.left).map t ≫
    ((L g.left).commShiftIso (q : ℤ)).hom.app ((S X.base.left).obj N) ≫ c⟦(q : ℤ)⟧') hX
  have h := integralDerivedHomCohomologyEquiv_pullback P g (q : ℤ) c (θ.symm x)
  change θ' _ = pull (θ (θ.symm x)) at h
  have hz := congrArg θ'.symm (h.trans (congrArg pull (θ.apply_symm_apply x)))
  simp only [AddEquiv.symm_apply_apply] at hz
  exact hY.trans (hz.symm.trans (hD.symm.trans hx.symm))

end Integral

end Langlands.Geometry.LambdaAdicRealization

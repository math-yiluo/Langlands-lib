import Langlands.Ngo.Counting.CompactFrobenius
import WeilConjectures.TraceFormula.Main
import WeilConjectures.TraceFormula.WeilIdentityStructureOfId

/-! # Model Frobenius and compactification -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting.FrobeniusComparison

universe u

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [-instance] ProEtale.ModuleRingedComparison.internalPullMonoidal
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "kbar" => AlgebraicClosure k

section Unit

private theorem absolute_unit {S : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    (upperStarIterateFrobeniusIso Λ hp hS n).hom.app (𝟙_ _) =
      (Functor.Monoidal.εIso (upperStar Λ (S.iterateFrobenius hp hS n))).inv := by
  refine Mod.hom_ext_of_extendUnitHom _ ?_
  rw [extendUnitHom_comp_upperStarIterateFrobeniusIso_hom_app_hom,
    Functor.Monoidal.εIso_inv]
  exact (ProEtale.upperStarIterateFrobeniusIso_hom_app_upperStarFromPoint hp hS n Λ).trans
    (extendUnitHom_η_upperStar Λ (S.iterateFrobenius hp hS n)).symm

private theorem cast_unit {S T : Scheme.{u}} {f g : S ⟶ T} (h : f = g) :
    (upperStarEqToIso Λ h).hom.app (𝟙_ _) ≫ (Functor.Monoidal.εIso (upperStar Λ g)).inv =
      (Functor.Monoidal.εIso (upperStar Λ f)).inv := by
  subst g
  rw [upperStarEqToIso_hom_app, eqToHom_refl, Category.id_comp]

private theorem derived_unit {S : Scheme.{u}}
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    (f : S ⟶ S) (e : upperStar R f ≅ 𝟭 _)
    (h : e.hom.app (𝟙_ _) = (Functor.Monoidal.εIso (upperStar R f)).inv) :
    (Functor.leftDerivedFunctorIdIso e).hom.app (𝟙_ _) = (leftDerivedUpperStarUnitIso R f).hom := by
  rw [leftDerivedUpperStarUnitIso_hom_eq, ← h, ← Functor.mapHomotopyCategorySingleHom_id]
  exact Functor.leftDerivedFunctorIdIso_hom_app_Qh_obj e (𝟙_ _)

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
private theorem model_unit :
    (leftDerivedUpperStarFrobeniusIso ℓ X 1).hom.app (𝟙_ _) =
      (leftDerivedUpperStarUnitIso Λ (frobeniusIterate (overFrobenius X) 1).left).hom := by
  have h : (upperStarFrobeniusIso ℓ X 1).hom.app (𝟙_ _) =
      (Functor.Monoidal.εIso (upperStar Λ (frobeniusIterate (overFrobenius X) 1).left)).inv := by
    rw [upperStarFrobeniusIso_eq, Iso.trans_hom, NatTrans.comp_app, absolute_unit, cast_unit]
  exact derived_unit Λ _ (upperStarFrobeniusIso ℓ X 1) h

private theorem derived_cast_unit {S T : Scheme.{u}} {f g : S ⟶ T} (h : f = g) :
    eqToHom (congrArg (fun t ↦ (upperStar Λ t).leftDerivedFunctor.obj (𝟙_ _)) h) ≫
      (leftDerivedUpperStarUnitIso Λ g).hom = (leftDerivedUpperStarUnitIso Λ f).hom := by
  subst g
  rw [eqToHom_refl, Category.id_comp]

private theorem unit_square {S T : Scheme.{u}} (P : S ⟶ T) (F : S ⟶ S) (G : T ⟶ T)
    (h : F ≫ P = P ≫ 𝟙 T ≫ G) (e : (upperStar Λ G).leftDerivedFunctor ≅ 𝟭 _)
    (he : e.hom.app (𝟙_ _) = (leftDerivedUpperStarUnitIso Λ G).hom) :
    (upperStar Λ F).leftDerivedFunctor.map (leftDerivedUpperStarUnitIso Λ P).hom ≫
      (leftDerivedUpperStarUnitIso Λ F).hom =
    (((leftDerivedUpperStarComp Λ F P).inv.app (𝟙_ _) ≫
      eqToHom (congrArg (fun t ↦ (upperStar Λ t).leftDerivedFunctor.obj (𝟙_ _))
        h) ≫
      (leftDerivedUpperStarComp Λ P (𝟙 T ≫ G)).hom.app (𝟙_ _) ≫
      (upperStar Λ P).leftDerivedFunctor.map
        ((leftDerivedUpperStarComp Λ (𝟙 T) G).hom.app (𝟙_ _) ≫
         (upperStar Λ (𝟙 T)).leftDerivedFunctor.map
           (e.hom.app (𝟙_ _)))) ≫
      (upperStar Λ P).leftDerivedFunctor.map ((leftDerivedUpperStarId Λ T).hom.app (𝟙_ _))) ≫
      (leftDerivedUpperStarUnitIso Λ P).hom := by
  rw [he, leftDerivedUpperStarId_hom_app_unit,
    ← cancel_epi ((leftDerivedUpperStarComp Λ F P).hom.app (𝟙_ _))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, leftDerivedUpperStarComp_hom_app_unit]
  rw [← Category.assoc ((upperStar Λ P).leftDerivedFunctor.map _), ← Functor.map_comp,
    Category.assoc, leftDerivedUpperStarComp_hom_app_unit, leftDerivedUpperStarComp_hom_app_unit,
    derived_cast_unit ℓ h]

/-- The model structure obtained by pulling back the unit with trivial descent is the
monoidal unit structure for the model Frobenius. -/
theorem modelUnit : Nonempty
    ((weilGeometricBaseChange kbar ℓ X 1 (Iso.refl X).hom).obj
      (WeilBoundedConstructible.ofId ℓ (X := X) (𝟙_ _)) ≅
     WeilBoundedConstructible.unit ℓ (baseChangeModelFrobenius kbar X 1 (Iso.refl X).hom)) := by
  refine ⟨Endofunctor.IsoAlgebra.isoMk (ObjectProperty.isoMk _
    (leftDerivedUpperStarUnitIso Λ (geometricBaseChangeProj (Ω := kbar) X))) ?_⟩
  rw [← Endofunctor.IsoAlgebra.str_hom, ← Endofunctor.IsoAlgebra.str_hom,
    weilGeometricBaseChange_obj_str, WeilBoundedConstructible.ofId_str]
  apply ObjectProperty.hom_ext
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_map_hom,
    weilGeometricBaseChangeComparison_hom_app_hom, geometricBaseChangeUpperStar_map_hom,
    boundedConstructibleUpperStarId_hom_app_hom,
    leftDerivedUpperStarModelFrobeniusComparison_hom_app, leftDerivedUpperStarModelFrobeniusIso_hom_app]
  exact unit_square ℓ (geometricBaseChangeProj (Ω := kbar) X)
    (baseChangeModelFrobenius kbar X 1 (Iso.refl X).hom).left
    (frobeniusIterate (overFrobenius X) 1).left
    (modelFrobenius_left_comp_proj' (Ω := kbar) X 1 (Iso.refl X).hom)
    (leftDerivedUpperStarFrobeniusIso ℓ X 1) (model_unit ℓ X)

end Unit

section Restriction

variable {X} {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] [Finite k] in
private theorem pull_id (Φ : X ⟶ X) (h : Φ ≫ 𝟙 X = 𝟙 X ≫ Φ)
    (K : WeilBoundedConstructible ℓ Φ) :
    Nonempty ((weilUpperStar ℓ Φ Φ (𝟙 X) h).obj K ≅ K) := by
  refine ⟨Endofunctor.IsoAlgebra.isoMk ((boundedConstructibleUpperStarId Λ ℓ X).app K.carrier) ?_⟩
  rw [← Endofunctor.IsoAlgebra.str_hom, ← Endofunctor.IsoAlgebra.str_hom,
    weilUpperStar_obj_str, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.app_hom,
    weilUpperStarComparison_hom_app, ← cancel_epi
      ((boundedConstructibleUpperStarComp Λ ℓ Φ (𝟙 X)).hom.app K.carrier)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [(boundedConstructibleUpperStarId Λ ℓ X).hom.naturality, Functor.id_map,
    ← Category.assoc, boundedConstructibleUpperStarComp_id_right_app,
    ← Category.assoc ((boundedConstructibleUpperStarComp Λ ℓ (𝟙 X) Φ).hom.app K.carrier),
    boundedConstructibleUpperStarComp_id_left_app, ← Category.assoc, eqToHom_trans]

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] [Finite k] in
private theorem pull_ofId (f : X ⟶ Y) (h : 𝟙 X ≫ f = f ≫ 𝟙 Y)
    (A : Dᵇc(Y.left)⟦Λ⟧) (B : Dᵇc(X.left)⟦Λ⟧)
    (e : (boundedConstructibleUpperStar Λ ℓ f).obj A ≅ B) :
    Nonempty ((weilUpperStar ℓ (𝟙 X) (𝟙 Y) f h).obj (WeilBoundedConstructible.ofId ℓ A) ≅
      WeilBoundedConstructible.ofId ℓ B) := by
  refine ⟨Endofunctor.IsoAlgebra.isoMk e ?_⟩
  rw [← Endofunctor.IsoAlgebra.str_hom, ← Endofunctor.IsoAlgebra.str_hom,
    weilUpperStar_obj_str, WeilBoundedConstructible.ofId_str, WeilBoundedConstructible.ofId_str,
    Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [(boundedConstructibleUpperStarId Λ ℓ X).hom.naturality e.hom, Functor.id_map, weilUpperStarComparison_hom_app]
  apply congrArg (· ≫ e.hom)
  change _ = ((boundedConstructibleUpperStarComp Λ ℓ (𝟙 X) f).inv.app A ≫ _ ≫ _) ≫ _
  rw [← cancel_epi ((boundedConstructibleUpperStarComp Λ ℓ (𝟙 X) f).hom.app A),
    boundedConstructibleUpperStarComp_id_left_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [boundedConstructibleUpperStarComp_id_right_app Λ ℓ f A, eqToHom_trans]

private def Interchange {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (f : B ⥤ A) (g : D ⥤ C) (p : A ⥤ C) (q : B ⥤ D) : Prop :=
  ∀ M, Nonempty (g.obj (q.obj M) ≅ p.obj (f.obj M))

private theorem cube_iso {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {f : B ⥤ A} {g : D ⥤ C} {a : A ⥤ A} {b : B ⥤ B} {p : A ⥤ C} {q : B ⥤ D}
    {c : C ⥤ C} {d : D ⥤ D} (e : b ⋙ f ≅ f ⋙ a) (u : q ⋙ g ≅ f ⋙ p)
    (w : d ⋙ g ≅ g ⋙ c) (s : p ⋙ c ≅ a ⋙ p) (t : q ⋙ d ≅ b ⋙ q)
    (h : Adjunction.CubeCondition e u w s t)
    (f' : Endofunctor.IsoAlgebra b ⥤ Endofunctor.IsoAlgebra a)
    (g' : Endofunctor.IsoAlgebra d ⥤ Endofunctor.IsoAlgebra c)
    (p' : Endofunctor.IsoAlgebra a ⥤ Endofunctor.IsoAlgebra c)
    (q' : Endofunctor.IsoAlgebra b ⥤ Endofunctor.IsoAlgebra d)
    (hf : f' = Endofunctor.IsoAlgebra.mapOfNatIso e.symm)
    (hg : g' = Endofunctor.IsoAlgebra.mapOfNatIso w.symm)
    (hp : p' = Endofunctor.IsoAlgebra.mapOfNatIso s)
    (hq : q' = Endofunctor.IsoAlgebra.mapOfNatIso t) :
    Interchange f' g' p' q' := by
  intro M
  subst f' g' p' q'
  refine ⟨Endofunctor.IsoAlgebra.isoMk (u.app M.carrier) ?_⟩
  rw [← Endofunctor.IsoAlgebra.str_hom, ← Endofunctor.IsoAlgebra.str_hom]
  simp only [Endofunctor.IsoAlgebra.mapOfNatIso_obj_carrier,
    Endofunctor.IsoAlgebra.mapOfNatIso_obj_str, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  have hn := u.hom.naturality M.str.hom
  simp only [Functor.comp_map] at hn
  rw [← cancel_epi (w.hom.app (q.obj M.carrier)), Iso.hom_inv_id_app_assoc,
    ← reassoc_of% (h M.carrier), ← p.map_comp, ← p.map_comp, Iso.hom_inv_id_app_assoc, hn]

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] in
omit [Finite k] in
private theorem star_eq (f : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y) (h : a ≫ f = f ≫ b) :
    weilUpperStar ℓ a b f h = Endofunctor.IsoAlgebra.mapOfNatIso
      (boundedConstructiblePullbackSquareComparison Λ ℓ (CommSq.mk h)).symm := rfl

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] in
private theorem base_eq (Ω : Type u) [Field Ω] [Algebra k Ω]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] (a : X ⟶ X) :
    weilGeometricBaseChange Ω ℓ X 1 a = Endofunctor.IsoAlgebra.mapOfNatIso
      (weilGeometricBaseChangeComparison Ω ℓ X 1 a) := rfl

omit [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] in
set_option maxHeartbeats 100000 in
private theorem pull_model (Ω : Type u) [Field Ω] [Algebra k Ω]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] (eX : X ≅ X) (eY : Y ≅ Y)
    (f : X ⟶ Y) (h : eX.hom ≫ f = f ≫ eY.hom) :
    Interchange (weilUpperStar ℓ _ _ f h)
      (weilUpperStar ℓ _ _ ((geometricBaseChange k Ω).map f)
        (baseChangeModelFrobenius_comp_map (Ω := Ω) 1 h))
      (weilGeometricBaseChange Ω ℓ X 1 eX.hom)
      (weilGeometricBaseChange Ω ℓ Y 1 eY.hom) := by
  exact cube_iso _ _ _ _ _ (geometricBaseChangePullbackComparison_cube ℓ Ω
    eX eY 1 (f := f) ⟨h⟩ ⟨baseChangeModelFrobenius_comp_map 1 h⟩)
    _ _ _ _ (star_eq ℓ f _ _ h) (star_eq ℓ _ _ _ (baseChangeModelFrobenius_comp_map 1 h))
    (base_eq ℓ Ω eX.hom) (base_eq ℓ Ω eY.hom)

end Restriction

section Point

variable (k)

/-- The point of the geometric base change of the base itself. -/
def pointLift : RationalPoint ((geometricBaseChange k kbar).obj (point k)) :=
  geometricBaseChangePoint (X := point k) (specAlgebraicClosure k) (Category.comp_id _)

omit [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar kbar).Prime] in
private theorem pointLift_ext {T : Over (Spec (.of kbar))}
    (f g : T ⟶ (geometricBaseChange k kbar).obj (point k)) : f = g := by
  ext1
  have h := isPullback_geometricBaseChangeProj (Ω := kbar) (point k)
  refine h.hom_ext ?_ ((Over.w f).trans (Over.w g).symm)
  have : IsIso (point k).hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  rw [← cancel_mono (point k).hom, Category.assoc, Category.assoc, h.w,
    ← Category.assoc, ← Category.assoc, Over.w, Over.w]

omit [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar kbar).Prime] in
private theorem pointLift_iso : IsIso (pointLift k) :=
  ⟨toPoint _, toPoint_ext _ _, pointLift_ext k _ _⟩

omit [Fact (ringChar k).Prime] [Fact (ringChar kbar).Prime] in
theorem pointLift_fixed : pointLift k ≫
    baseChangeModelFrobenius kbar (point k) 1 (Iso.refl _).hom = pointLift k :=
  pointLift_ext k _ _

end Point

local notation "Φ(" Z ")" => baseChangeModelFrobenius kbar Z 1 (Iso.hom (Iso.refl Z))
local notation "B(" Z ")" => weilGeometricBaseChange kbar ℓ Z 1 (Iso.hom (Iso.refl Z))

private theorem chain {C : Type*} [Category C] {U V W : C}
    (a : Nonempty (U ≅ V)) (b : Nonempty (V ≅ W)) : Nonempty (U ≅ W) :=
  ⟨a.some ≪≫ b.some⟩

private theorem mapped {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {U V : C}
    (a : Nonempty (U ≅ V)) : Nonempty (F.obj U ≅ F.obj V) := ⟨F.mapIso a.some⟩

set_option maxHeartbeats 100000 in
private theorem proper_fibre (hf : (Iso.refl X).hom ≫ toPoint X = toPoint X ≫ (Iso.refl _).hom)
    (K : WeilBoundedConstructible ℓ (Iso.refl X).hom) :
    Nonempty ((weilStalk ℓ _ _ (pointLift_fixed k)).obj
      ((weilLowerShriekOfFrobenius ℓ Φ(X) Φ(point k) ((geometricBaseChange k kbar).map (toPoint X))
        (IsPullback.of_hasPullback Φ(point k) ((geometricBaseChange k kbar).map (toPoint X))).flip
        (geometricBaseChangeRelativeFrobenius 1 hf) (relativeFrobenius_snd _ _ _ _)
        (relativeFrobenius_fst _ _ _ _)).obj ((B(X)).obj K)) ≅
      (weilCompactCohomology ℓ Φ(X)).obj ((B(X)).obj K)) := by
  have hi : Φ(X) ≫ 𝟙 _ = 𝟙 _ ≫ Φ(X) := by simp
  have := pointLift_iso k
  have hz : IsPullback (𝟙 _) (toPoint _) ((geometricBaseChange k kbar).map (toPoint X)) (pointLift k) :=
    IsPullback.of_horiz_isIso ⟨pointLift_ext k _ _⟩
  exact chain (nonempty_weilStalk_weilLowerShriekOfFrobenius_iso ℓ
      (IsPullback.of_hasPullback Φ(point k) ((geometricBaseChange k kbar).map (toPoint X))).flip
      (r := geometricBaseChangeRelativeFrobenius 1 hf) (relativeFrobenius_snd _ _ _ _)
      (relativeFrobenius_fst _ _ _ _) hi (pointLift_fixed k) hz ((B(X)).obj K))
    (mapped (weilCompactCohomology ℓ Φ(X)) (pull_id ℓ _ hi _))

set_option maxHeartbeats 100000 in
private theorem proper_K [IsProper (toPoint X).left]
    (hf : (Iso.refl X).hom ≫ toPoint X = toPoint X ≫ (Iso.refl _).hom) (K : WeilBoundedConstructible ℓ (Iso.refl X).hom) :
    Nonempty ((weilStalk ℓ _ _ (pointLift_fixed k)).obj
      ((B(point k)).obj ((weilLowerShriek ℓ (Iso.refl X) (Iso.refl (point k)) hf).obj K)) ≅
      (weilCompactCohomology ℓ Φ(X)).obj ((B(X)).obj K)) := by
  exact chain (mapped (weilStalk ℓ _ _ (pointLift_fixed k))
    (nonempty_weilGeometricBaseChange_weilLowerShriek_iso ℓ kbar
      (Iso.refl X) (Iso.refl (point k)) hf 1 K)) (proper_fibre ℓ X hf K)

set_option maxHeartbeats 100000 in
omit [Finite k] [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)] in
private theorem idShriekIso (A : Dᵇc(X.left)⟦Λ⟧) :
    Nonempty (WeilBoundedConstructible.ofId ℓ ((boundedConstructibleLowerShriek ℓ (toPoint X)).obj A) ≅
      (weilLowerShriek ℓ (Iso.refl X) (Iso.refl (point k)) (f := toPoint X) (toPoint_ext _ _)).obj
        (WeilBoundedConstructible.ofId ℓ A)) := by
  have h := weilCompactSupportCohomologyOfIdIso ℓ A
  unfold weilCompactSupportCohomology at h
  exact ⟨h.symm⟩

set_option maxHeartbeats 100000 in
private theorem proper_case [IsProper (toPoint X).left] (A : Dᵇc(X.left)⟦Λ⟧) :
    Nonempty ((weilStalk ℓ _ _ (pointLift_fixed k)).obj
      ((B(point k)).obj (WeilBoundedConstructible.ofId ℓ
        ((boundedConstructibleLowerShriek ℓ (toPoint X)).obj A))) ≅
      (weilCompactCohomology ℓ Φ(X)).obj ((B(X)).obj (WeilBoundedConstructible.ofId ℓ A))) := by
  exact chain (mapped (weilStalk ℓ _ _ (pointLift_fixed k))
    (mapped (B(point k)) (idShriekIso ℓ X A)))
    (proper_K ℓ X (toPoint_ext _ _) (WeilBoundedConstructible.ofId ℓ A))

section Open

open Limits

variable {X} {Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

section
omit [Finite k] [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)]

private theorem restrict_shriek (j : X ⟶ Y) [IsOpenImmersion j.left] (A : Dᵇc(X.left)⟦Λ⟧) :
    Nonempty ((boundedConstructibleUpperStar Λ ℓ j).obj
      ((boundedConstructibleLowerShriek ℓ j).obj A) ≅ A) := by
  have ff := (fullyFaithfulBoundedConstructibleOpenImmersionLowerShriek Λ ℓ j).ofIso
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j).symm
  have := ff.full
  have := ff.faithful
  exact ⟨(asIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j).unit.app A)).symm⟩

private theorem disjoint_zero (j : X ⟶ Y) [IsOpenImmersion j.left] (i : Z ⟶ Y)
    (h : IsCompl (Set.range i.left.base) (Set.range j.left.base)) (A : Dᵇc(X.left)⟦Λ⟧) :
    IsZero ((boundedConstructibleUpperStar Λ ℓ i).obj
      ((boundedConstructibleLowerShriek ℓ j).obj A)) :=
  (isZero_boundedConstructibleUpperStar_obj_openImmersionLowerShriek Λ ℓ j i h.disjoint.symm A).of_iso
    ((boundedConstructibleUpperStar Λ ℓ i).mapIso
      ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j).app A))

private theorem counit_iso (j : X ⟶ Y) [IsOpenImmersion j.left] (i : Z ⟶ Y) [IsClosedImmersion i.left]
    (h : IsCompl (Set.range i.left.base) (Set.range j.left.base)) (A : Dᵇc(Y.left)⟦Λ⟧)
    (hz : IsZero ((boundedConstructibleUpperStar Λ ℓ i).obj A)) :
    IsIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j).counit.app A) := by
  have : QuasiCompact (j.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact j.left := QuasiCompact.of_comp j.left Y.hom
  refine isIso_of_isIso_boundedConstructibleUpperStar_map_of_isCompl Λ ℓ i j h _ ?_ ?_
  · have ff := (fullyFaithfulBoundedConstructibleOpenImmersionLowerShriek Λ ℓ j).ofIso
      (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j).symm
    have := ff.full
    have := ff.faithful
    infer_instance
  · have hs := disjoint_zero ℓ j i h ((boundedConstructibleUpperStar Λ ℓ j).obj A)
    exact ⟨⟨hz.to_ _, hs.eq_of_src _ _, hz.eq_of_src _ _⟩⟩

private theorem open_compact (j : X ⟶ Y) [IsOpenImmersion j.left]
    {a : X ⟶ X} [IsFinite a.left] [IsUniversalHomeomorphism a.left]
    {b : Y ⟶ Y} [IsFinite b.left] [IsUniversalHomeomorphism b.left]
    (hj : a ≫ j = j ≫ b) (K : WeilBoundedConstructible ℓ b)
    (hc : IsIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j).counit.app K.carrier)) :
    Nonempty ((weilCompactCohomology ℓ a).obj ((weilUpperStar ℓ _ _ j hj).obj K) ≅
      (weilCompactCohomology ℓ b).obj K) := by
  let e := (boundedConstructibleLowerShriekCompToPoint ℓ j).app
    ((boundedConstructibleUpperStar Λ ℓ j).obj K.carrier)
  let d := (boundedConstructibleLowerShriek ℓ (toPoint Y)).mapIso
    (asIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j).counit.app K.carrier))
  refine ⟨Endofunctor.IsoAlgebra.isoMk (e.symm ≪≫ d)
    (WeilBoundedConstructible.isoMk_condition_of_frobenius _ ?_)⟩
  have h := WeilBoundedConstructible.compactFrobeniusOpenPiece_comp_counit hj K
  let F := ((weilUpperStar ℓ _ _ j hj).obj K).compactFrobenius
  change (e.hom ≫ F ≫ e.inv) ≫ d.hom = d.hom ≫ K.compactFrobenius at h
  change F ≫ e.inv ≫ d.hom = (e.inv ≫ d.hom) ≫ K.compactFrobenius
  rw [Category.assoc e.inv, ← h, Category.assoc e.hom, Category.assoc F, Iso.inv_hom_id_assoc]

private theorem ofId_iso {A B : Dᵇc(X.left)⟦Λ⟧} (e : A ≅ B) :
    Nonempty (WeilBoundedConstructible.ofId ℓ A ≅ WeilBoundedConstructible.ofId ℓ B) :=
  ⟨Endofunctor.IsoAlgebra.isoMk e ((boundedConstructibleUpperStarId Λ ℓ X).hom.naturality e.hom)⟩

end

local notation "G" => geometricBaseChange k kbar

omit [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar kbar).Prime]
  [Fact (ringChar kbar ≠ ℓ)] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] in
private theorem base_range (j : X ⟶ Y) :
    Set.range ((G).map j).left.base = (geometricBaseChangeProj (Ω := kbar) Y).base ⁻¹' Set.range j.left.base :=
  Scheme.range_snd_of_isPullback (isPullback_geometricBaseChange_map_left j).flip

private theorem base_zero (A : Dᵇc(X.left)⟦Λ⟧) (h : IsZero A) :
    IsZero ((geometricBaseChangeUpperStar kbar ℓ X).obj A) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  rw [← CategoryTheory.Functor.map_id, h]
  apply ObjectProperty.hom_ext
  change (upperStar Λ (geometricBaseChangeProj (Ω := kbar) X)).leftDerivedFunctor.map
    (0 : A.obj ⟶ A.obj) = 0
  exact CategoryTheory.Functor.map_zero _ _ _

private theorem base_counit (j : X ⟶ Y) [IsOpenImmersion j.left] [IsOpenImmersion ((G).map j).left]
    (A : Dᵇc(X.left)⟦Λ⟧) :
    IsIso ((boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ ((G).map j)).counit.app
      ((geometricBaseChangeUpperStar kbar ℓ Y).obj ((boundedConstructibleLowerShriek ℓ j).obj A))) := by
  let i := overClosedComplement j
  have : IsClosedImmersion ((G).map i).left :=
    MorphismProperty.of_isPullback (isPullback_geometricBaseChange_map_left i).flip inferInstance
  have h : IsCompl (Set.range ((G).map i).left.base) (Set.range ((G).map j).left.base) := by
    rw [base_range i, base_range j]
    exact (isCompl_range_overClosedComplement j).preimage _
  refine counit_iso ℓ ((G).map j) ((G).map i) h _ ?_
  exact (base_zero ℓ _ (disjoint_zero ℓ j i (isCompl_range_overClosedComplement j) A)).of_iso
    ((geometricBaseChangePullbackComparison ℓ kbar i).app _)

private theorem model_restrict (j : X ⟶ Y) [IsOpenImmersion j.left]
    (h : (Iso.refl X).hom ≫ j = j ≫ (Iso.refl Y).hom) :
    Nonempty ((weilUpperStar ℓ _ _ ((G).map j) (baseChangeModelFrobenius_comp_map 1 h)).obj
        ((B(Y)).obj (WeilBoundedConstructible.ofId ℓ ((boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _)))) ≅
      WeilBoundedConstructible.unit ℓ Φ(X)) := by
  have a := pull_model ℓ kbar (Iso.refl X) (Iso.refl Y) j h
  exact chain (a _) (chain (mapped (B(X)) (pull_ofId ℓ j h _ _ (restrict_shriek ℓ j (𝟙_ _)).some))
    (modelUnit ℓ X))

private theorem model_open (j : X ⟶ Y) [IsOpenImmersion j.left] :
    Nonempty ((weilCompactCohomology ℓ Φ(X)).obj (WeilBoundedConstructible.unit ℓ Φ(X)) ≅
      (weilCompactCohomology ℓ Φ(Y)).obj
        ((B(Y)).obj (WeilBoundedConstructible.ofId ℓ ((boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _))))) := by
  have : IsOpenImmersion ((G).map j).left :=
    MorphismProperty.of_isPullback (isPullback_geometricBaseChange_map_left j).flip inferInstance
  have h : (Iso.refl X).hom ≫ j = j ≫ (Iso.refl Y).hom := by simp
  refine chain (mapped (weilCompactCohomology ℓ Φ(X)) ⟨(model_restrict ℓ j h).some.symm⟩)
    (open_compact ℓ ((G).map j) (baseChangeModelFrobenius_comp_map 1 h) _ ?_)
  rw [weilGeometricBaseChange_obj_carrier]
  exact base_counit ℓ j (𝟙_ _)

private theorem model_compactification (j : X ⟶ Y) [IsOpenImmersion j.left]
    [IsProper (toPoint Y).left] :
    Nonempty ((weilCompactCohomology ℓ Φ(X)).obj (WeilBoundedConstructible.unit ℓ Φ(X)) ≅
      (weilStalk ℓ _ _ (pointLift_fixed k)).obj
        ((B(point k)).obj (WeilBoundedConstructible.ofId ℓ (compactUnit ℓ X)))) := by
  exact chain (model_open ℓ j) (chain
    ⟨(proper_case ℓ Y ((boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _))).some.symm⟩
    (mapped (weilStalk ℓ _ _ (pointLift_fixed k)) (mapped (B(point k))
      (ofId_iso ℓ ((boundedConstructibleLowerShriekCompToPoint ℓ j).app (𝟙_ _))))))

end Open

/-- Compact cohomology of the unit with the model action, as the stalk of the
compact cohomology over the finite field, with the operator retained. -/
theorem modelComparison :
    Nonempty ((weilCompactCohomology ℓ Φ(X)).obj (WeilBoundedConstructible.unit ℓ Φ(X)) ≅
      (weilStalk ℓ _ _ (pointLift_fixed k)).obj
        ((B(point k)).obj (WeilBoundedConstructible.ofId ℓ (compactUnit ℓ X)))) := by
  let c := compactificationOverField (toPoint X)
  have : IsProper (toPoint c.overObj).left := by
    rw [toPoint_ext (toPoint c.overObj) c.overG]
    infer_instance
  exact model_compactification ℓ c.overI

end Langlands.Ngo.Counting.FrobeniusComparison

import Langlands.Ngo.Counting.CompactConjugacy
import Langlands.Ngo.Counting.GeometricCompactProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleShift
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresented.Sections

/-! # Compact supports over isomorphic fields -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Scheme
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting
namespace CompactConjugacy

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L]
  [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
  [Fact (ringChar L).Prime] [Fact (ringChar L ≠ ℓ)]

/-! ### Restriction along the base isomorphism

Use the same scheme compactifications over both fields. Their refinement maps
and the exchange maps in a composition triangle depend only on the scheme maps.
-/
section Restrict

variable (b : Spec (.of L) ⟶ Spec (.of K)) [IsIso b]
  {X Y Z : Over (Spec (.of L))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

local instance finiteTypeMap (T : Over (Spec (.of L))) [LocallyOfFiniteType T.hom] :
    LocallyOfFiniteType ((Over.map b).obj T).hom := inferInstanceAs (LocallyOfFiniteType (T.hom ≫ b))
local instance quasiCompactMap (T : Over (Spec (.of L))) [QuasiCompact T.hom] :
    QuasiCompact ((Over.map b).obj T).hom := inferInstanceAs (QuasiCompact (T.hom ≫ b))
local instance separatedMap (T : Over (Spec (.of L))) [IsSeparated T.hom] :
    IsSeparated ((Over.map b).obj T).hom := inferInstanceAs (IsSeparated (T.hom ≫ b))

local notation "compareIso" => boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl

open ExchangeFormalism

set_option maxHeartbeats 1000000 in
private lemma refine_res (f : X ⟶ Y) {c d : Compactification f.left}
    (r : c.Refinement d) (h : IsPullback (𝟙 X.left) c.i d.i r.hom) :
    boundedConstructibleLowerShriekOverRefinementIso ℓ
      (Compactification.overRefinementOfRefinement (f := (Over.map b).map f) r h) =
    boundedConstructibleLowerShriekOverRefinementIso ℓ
      (Compactification.overRefinementOfRefinement (f := f) r h) := by
  apply Iso.ext
  unfold boundedConstructibleLowerShriekOverRefinementIso
  rw [boundedConstructibleLowerShriekRefinementIso'_hom_eq,
    boundedConstructibleLowerShriekRefinementIso'_hom_eq]
  dsimp +instances only [refinementComparison, pfComp', pfId, exchange, baseChange, sqIso, pbComp']
  delta boundedConstructibleExchangeFormalism
  dsimp +instances only [shriek]
  delta boundedConstructibleUpperStarLowerStarAdjunction
    boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
  delta boundedConstructibleUpperStarComp boundedConstructibleUpperStarId
    boundedConstructibleUpperStarCompatibility boundedConstructibleLowerStarCompatibility
    boundedConstructibleOpenImmersionLowerShriekCompatibility boundedConstructibleLowerStar
    boundedConstructibleOpenImmersionLowerShriek boundedConstructibleUpperStar
  dsimp +instances only [Compactification.overRefinementOfRefinement, Compactification.overI,
    Compactification.overG, Compactification.overObj, SepFinType.homMk, SepFinType.mk,
    ObjectProperty.homMk, ObjectProperty.FullSubcategory.id_hom,
    ObjectProperty.FullSubcategory.comp_hom, Over.map_map_left, Over.map_obj_left,
    Over.id_left, Over.comp_left, Over.homMk_left, Over.mk_left]
  dsimp +instances only [Over.Hom.left, Over.homMk, CostructuredArrow.homMk]

set_option maxHeartbeats 400000 in
private lemma compare_res (f : X ⟶ Y) (c d : Compactification f.left) :
    compareIso (f := (Over.map b).map f) ℓ c d = compareIso (f := f) ℓ c d := by
  have : QuasiCompact f.left := by
    have : QuasiCompact (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
    exact .of_comp f.left Y.hom
  rw [boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl_eq_trans_symm ℓ
        (Compactification.overRefinementOfRefinement (f := (Over.map b).map f) _ (c.isPullback_infFst d).flip)
        (Compactification.overRefinementOfRefinement (f := (Over.map b).map f) _ (c.isPullback_infSnd d).flip),
      boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl_eq_trans_symm ℓ
        (Compactification.overRefinementOfRefinement (f := f) _ (c.isPullback_infFst d).flip)
        (Compactification.overRefinementOfRefinement (f := f) _ (c.isPullback_infSnd d).flip)]
  rw [refine_res ℓ b f _ (c.isPullback_infFst d).flip,
    refine_res ℓ b f _ (c.isPullback_infSnd d).flip]
  rfl

set_option maxHeartbeats 1000000 in
private lemma comp_res (f : X ⟶ Y) (g : Y ⟶ Z) :
    boundedConstructibleLowerShriekComp_padicAlgCl ℓ ((Over.map b).map f) ((Over.map b).map g) =
    boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g := by
  -- Compute both composition isomorphisms using a single triangle.
  let T := chosenTriangle f g
  apply Iso.ext
  rw [boundedConstructibleLowerShriekComp_padicAlgCl_hom_eq_triangle ℓ ((Over.map b).map f) ((Over.map b).map g) T,
    boundedConstructibleLowerShriekComp_padicAlgCl_hom_eq_triangle ℓ f g T,
    compare_res ℓ b f, compare_res ℓ b g, compare_res ℓ b (f ≫ g)]
  dsimp +instances only [compIso, shComp', pfComp', exchange, baseChange, sqIso, pbComp',
    triangleShriekTriangle, Compactification.Triangle.overCfg, Compactification.Triangle.overQ,
    Compactification.Triangle.overP]
  delta boundedConstructibleExchangeFormalism
  dsimp +instances only [shriek]
  delta boundedConstructibleUpperStarLowerStarAdjunction
    boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
  delta boundedConstructibleUpperStarComp
    boundedConstructibleUpperStarCompatibility boundedConstructibleLowerStarCompatibility
    boundedConstructibleOpenImmersionLowerShriekCompatibility boundedConstructibleLowerStar
    boundedConstructibleOpenImmersionLowerShriek boundedConstructibleUpperStar
  dsimp +instances only [Compactification.overI,
    Compactification.overG, Compactification.overObj, SepFinType.homMk, SepFinType.mk,
    ObjectProperty.homMk, ObjectProperty.FullSubcategory.id_hom,
    ObjectProperty.FullSubcategory.comp_hom, Over.map_map_left, Over.map_obj_left,
    Over.id_left, Over.comp_left, Over.homMk_left, Over.mk_left]
  dsimp +instances only [Over.Hom.left, Over.homMk, CostructuredArrow.homMk]
  all_goals rfl

local instance properMap (f : X ⟶ Y) [IsProper f.left] : IsProper ((Over.map b).map f).left :=
  inferInstanceAs (IsProper f.left)

set_option maxHeartbeats 550000 in
private lemma proper_res (f : X ⟶ Y) [IsProper f.left] :
    boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ ((Over.map b).map f) =
      boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f := by
  rw [boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_eq,
    boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_eq, compare_res ℓ b f]
  rfl

private lemma eps_res (f : X ⟶ Y) :
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar
      (Profinite.padicAlgClRingObj ℓ) ℓ ((Over.map b).map f))).inv =
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar
      (Profinite.padicAlgClRingObj ℓ) ℓ f)).inv := by
  ext1
  rw [boundedConstructibleUpperStar_εIso_inv_hom, boundedConstructibleUpperStar_εIso_inv_hom]
  rfl

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
set_option maxHeartbeats 500000 in
private lemma compPoint_congr {a a' : X ⟶ Y} (e : a = a') (M : Dᵇc(X.left)⟦Λ⟧)
    {N : Dᵇc(Y.left)⟦Λ⟧} (t : (boundedConstructibleLowerShriek ℓ a').obj M ⟶ N) :
    (boundedConstructibleLowerShriekCompToPoint ℓ a).inv.app M ≫
      (boundedConstructibleLowerShriek ℓ (toPoint Y)).map
      (eqToHom (congrArg (fun t : X ⟶ Y ↦ (boundedConstructibleLowerShriek ℓ t).obj M) e) ≫ t) =
    (boundedConstructibleLowerShriekCompToPoint ℓ a').inv.app M ≫
      (boundedConstructibleLowerShriek ℓ (toPoint Y)).map t := by
  subst e
  simp

set_option maxHeartbeats 1400000 in
private lemma point_res (g : Y ⟶ Y) (M : Dᵇc(Y.left)⟦Λ⟧) :
    (boundedConstructibleLowerShriekCompToPoint ℓ ((Over.map b).map (toPoint Y))).inv.app M ≫
        (boundedConstructibleLowerShriek ℓ (toPoint ((Over.map b).obj (point L)))).map
          ((boundedConstructibleLowerShriekCompToPoint ℓ g).inv.app M) =
      (boundedConstructibleLowerShriekCompToPoint ℓ ((Over.map b).map g)).inv.app M ≫
        (boundedConstructibleLowerShriekCompToPoint ℓ ((Over.map b).map (toPoint Y))).inv.app
          ((boundedConstructibleLowerShriek ℓ g).obj M) := by
  have h : (Over.map b).map (toPoint Y) =
      (Over.map b).map g ≫ (Over.map b).map (toPoint Y) := by
    rw [← Functor.map_comp, comp_toPoint]
  refine Eq.trans ?_ (boundedConstructibleLowerShriekCompToPoint_assoc ℓ ((Over.map b).map g)
    ((Over.map b).map (toPoint Y)) M)
  rw [comp_res ℓ b g (toPoint Y)]
  rw [boundedConstructibleLowerShriekCompToPoint_inv_app ℓ g]
  have q := compPoint_congr ℓ h M
    ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ ((Over.map b).map g)
      ((Over.map b).map (toPoint Y))).hom.app M)
  rw [comp_res ℓ b g (toPoint Y)] at q
  exact q

private lemma pullAux {C S T : Type*} [Category C] [Category S] [Category T]
    {A : C ⥤ S} {B : C ⥤ T} {P : S ⥤ T} (e : A ⋙ P ≅ B)
    {G : C ⥤ C} (c : G ⋙ A ≅ A) (d : G ⋙ B ≅ B)
    {W V : C} (u : W ⟶ G.obj V) (v : V ⟶ W)
    (h : e.inv.app V ≫ P.map (c.inv.app V) = d.inv.app V ≫ e.inv.app (G.obj V)) :
    (B.map u ≫ d.hom.app V ≫ B.map v) ≫ e.inv.app W =
      e.inv.app W ≫ P.map (A.map u ≫ c.hom.app V ≫ A.map v) := by
  have h' : d.hom.app V ≫ e.inv.app V = e.inv.app (G.obj V) ≫ P.map (c.hom.app V) := by
    apply (cancel_epi (d.inv.app V)).mp
    rw [Iso.inv_hom_id_app_assoc, ← Category.assoc, ← h, Category.assoc,
      ← P.map_comp, Iso.inv_hom_id_app, P.map_id]
    exact (Category.comp_id _).symm
  simp only [Category.assoc, P.map_comp]
  rw [e.inv.naturality v, reassoc_of% h', e.inv.naturality_assoc u]
  rfl

local instance properPoint : IsProper (toPoint ((Over.map b).obj (point L))).left := by
  rw [toPoint_left]
  exact inferInstanceAs (IsProper (𝟙 (Spec (.of L)) ≫ b))

set_option maxHeartbeats 750000 in
private def pointPush : Dᵇc((point L).left)⟦Λ⟧ ⥤ Dᵇc((point K).left)⟦Λ⟧ := by
  have Q := boundedConstructibleLowerShriek ℓ (toPoint ((Over.map b).obj (point L)))
  dsimp +instances only [Over.map_obj_left] at Q
  exact Q

variable (Y) in
set_option maxHeartbeats 700000 in
private def splitIso : boundedConstructibleLowerShriek ℓ (toPoint Y) ⋙ pointPush ℓ b ≅
    boundedConstructibleLowerShriek (X := (Over.map b).obj Y) ℓ (toPoint ((Over.map b).obj Y)) :=
  boundedConstructibleLowerShriekCompToPoint ℓ ((Over.map b).map (toPoint Y))

set_option maxHeartbeats 1100000 in
private lemma pull_res (g : Y ⟶ Y) [IsProper g.left] :
    compactUnitMap ℓ ((Over.map b).map g) ≫
        (splitIso ℓ b Y).inv.app (𝟙_ _) =
      (splitIso ℓ b Y).inv.app (𝟙_ _) ≫
        (pointPush ℓ b).map
          (compactUnitMap ℓ g) := by
  unfold compactUnitMap compactUnit
  rw [compactPullback_app, compactPullback_app, proper_res ℓ b g, eps_res ℓ b g]
  have key := pullAux (A := boundedConstructibleLowerShriek ℓ (toPoint Y))
    (G := boundedConstructibleLowerShriek ℓ g)
    (splitIso ℓ b Y)
    (boundedConstructibleLowerShriekCompToPoint ℓ g)
    (boundedConstructibleLowerShriekCompToPoint ℓ ((Over.map b).map g))
    ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app (𝟙_ _) ≫
      (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).inv.app _)
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar Λ ℓ g)).inv (point_res ℓ b g _)
  simp only [Category.assoc, Functor.map_comp] at key ⊢
  exact key

end Restrict

/-! ### The shifted unit and its scalar endomorphisms

Compute scalars on the regular module first. Passage to a complex in degree
zero and then to a shift preserves the intertwining relation by naturality.
-/
section Scalars
open MonObj Functor.LaxMonoidal

local instance essentiallySmallProfinite : EssentiallySmall.{u + 1} Profinite.{u} :=
  essentiallySmallSelf.{0} _

local instance condensedAbMonoidalCategory :
    MonoidalCategory (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) :=
  Sheaf.monoidalCategory _ _

local instance (priority := 30000) smallDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private lemma mapConstant {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (t : F ⋙ G ⟶ H) [t.IsMonoidal] {A : C} (a : 𝟙_ C ⟶ A) :
    (ε G ≫ G.map (ε F ≫ F.map a)) ≫ t.app A = ε H ≫ H.map a := by
  have h := t.naturality a
  simp only [Functor.comp_map] at h
  rw [Functor.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc]
  exact (reassoc_of% (NatTrans.IsMonoidal.unit (τ := t))) _

set_option maxHeartbeats 750000 in
private lemma constants {S T : Scheme.{u}} (f : S ⟶ T) (a : Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :
    Γ.map (condensedPullbackHom Λ f)
        (Γ.mapFunctor (f)^*[Ab.{u + 1}] (Γ.mapFunctor (upperStarFromPoint T) a)) =
      Γ.mapFunctor (upperStarFromPoint S) a := by
  apply Γ.ext
  exact mapConstant (upperStarFromPoint T) (f)^*[Ab.{u + 1}] (upperStarFromPoint S)
    (upperStarFromPointComp f).hom a.hom

omit [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
  [Fact (ringChar L).Prime] [Fact (ringChar L ≠ ℓ)] in
set_option maxHeartbeats 750000 in
private lemma scalarUnderived (f : (point L).left ⟶ (point K).left) (a : PadicAlgCl ℓ) :
    (upperStarObjRegularIso Λ f).inv ≫
        (f)^*⟦Λ⟧.map (pointUnitEndRingHom ℓ K a).asHom =
      (pointUnitEndRingHom ℓ L a).asHom ≫ (upperStarObjRegularIso Λ f).inv := by
  have h := restrictEnd_regularEndRingHom Λ f
    (Γ.mapFunctor (upperStarFromPoint (point K).left) (Profinite.PadicAlgCl.constRingHom ℓ a))
  rw [constants, restrictEnd_apply] at h
  apply (cancel_mono (upperStarObjRegularIso Λ f).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg End.asHom h

private abbrev unitSingle (k : Type u) [Field k] :=
  HomologicalComplex.single (PointMod ℓ k) (ComplexShape.up ℤ) 0 ⋙
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

private lemma cancelUnit {C : Type*} [Category C] [Preadditive C] {W : C}
    {R : Type*} [Ring R] (f : R →+* End W) (hf : Function.Bijective f)
    (e : W ≅ W) (he : e.inv = 𝟙 W) (x : End W) :
    (f ((RingEquiv.ofBijective f hf).symm (e.conjRingEquiv x))).asHom = x.asHom := by
  have h : e = Iso.refl _ := Iso.ext (by rw [← Category.comp_id e.hom, ← he, e.hom_inv_id]; rfl)
  rw [show f ((RingEquiv.ofBijective f hf).symm (e.conjRingEquiv x)) = e.conjRingEquiv x from
    (RingEquiv.ofBijective f hf).apply_symm_apply _, h]
  simp

omit [Fact (ringChar K).Prime] in
set_option maxHeartbeats 1200000 in
private lemma scalarDerived (a : PadicAlgCl ℓ) :
    (pointScalar ℓ K a).asHom =
      (unitSingle ℓ K).map (pointUnitEndRingHom ℓ K a).asHom := by
  unfold pointScalar padicAlgClUnitEndRingHom boundedConstructibleUnitEndRingHom
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  refine Eq.trans (cancelUnit _ _ _ ?_ _) ?_
  · rfl
  · rfl

private def singleComparison (k : Type u) [Field k] :
    DerivedCategory.singleFunctor (PointMod ℓ k) 0 ≅ unitSingle ℓ k :=
  DerivedCategory.singleFunctorIsoCompQ _ 0 ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso _).symm

section
variable (f : (point L).left ⟶ (point K).left)

set_option maxHeartbeats 750000 in
private def pullSingle : unitSingle ℓ K ⋙ L((f)^*⟦Λ⟧) ≅ (f)^*⟦Λ⟧ ⋙ unitSingle ℓ L :=
  Functor.isoWhiskerRight (singleComparison ℓ K).symm _ ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoMapDerivedCategory Λ f) ≪≫
    (f)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0 ≪≫
    Functor.isoWhiskerLeft _ (singleComparison ℓ L)

private def liftIso {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    {A : C ⥤ D} {F : D ⥤ H} {G : C ⥤ E} {B : E ⥤ H} (t : A ⋙ F ≅ G ⋙ B)
    {x : C} {y : E} (e : y ≅ G.obj x) : B.obj y ≅ F.obj (A.obj x) :=
  B.mapIso e ≪≫ (t.app x).symm

private lemma liftIso_map {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    {A : C ⥤ D} {F : D ⥤ H} {G : C ⥤ E} {B : E ⥤ H} (t : A ⋙ F ≅ G ⋙ B)
    {x : C} {y : E} (e : y ≅ G.obj x) (s : x ⟶ x) (r : y ⟶ y)
    (h : e.hom ≫ G.map s = r ≫ e.hom) :
    (liftIso t e).hom ≫ F.map (A.map s) = B.map r ≫ (liftIso t e).hom := by
  have hn := t.inv.naturality s
  simp only [Functor.comp_map] at hn
  simp only [liftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← hn, ← B.map_comp_assoc, h, B.map_comp, Category.assoc]

set_option maxHeartbeats 750000 in
private def pullUnit : 𝟙_ (DerivedCategory (PointMod ℓ L)) ≅
    L((f)^*⟦Λ⟧).obj (𝟙_ (DerivedCategory (PointMod ℓ K))) :=
  liftIso (pullSingle ℓ f) (upperStarObjRegularIso Λ f).symm

omit [Fact (ringChar K).Prime] [Fact (ringChar L).Prime] in
set_option maxHeartbeats 750000 in
private lemma pullUnit_scalar (a : PadicAlgCl ℓ) :
    (pullUnit ℓ f).hom ≫ L((f)^*⟦Λ⟧).map (pointScalar ℓ K a).asHom =
      (pointScalar ℓ L a).asHom ≫ (pullUnit ℓ f).hom := by
  rw [scalarDerived, scalarDerived]
  exact liftIso_map (pullSingle ℓ f) (upperStarObjRegularIso Λ f).symm
    (pointUnitEndRingHom ℓ K a).asHom (pointUnitEndRingHom ℓ L a).asHom (scalarUnderived ℓ f a)

private def pullShift (n : ℤ) : shiftedUnit ℓ L n ≅ L((f)^*⟦Λ⟧).obj (shiftedUnit ℓ K n) :=
  liftIso (L((f)^*⟦Λ⟧).commShiftIso n) (pullUnit ℓ f)

omit [Fact (ringChar K).Prime] [Fact (ringChar L).Prime] in
private lemma pullShift_scalar (n : ℤ) (a : PadicAlgCl ℓ) :
    (pullShift ℓ f n).hom ≫ L((f)^*⟦Λ⟧).map
        ((shiftFunctor _ n).map (pointScalar ℓ K a).asHom) =
      (shiftFunctor _ n).map (pointScalar ℓ L a).asHom ≫ (pullShift ℓ f n).hom :=
  liftIso_map (L((f)^*⟦Λ⟧).commShiftIso n) (pullUnit ℓ f)
    (pointScalar ℓ K a).asHom (pointScalar ℓ L a).asHom (pullUnit_scalar ℓ f a)

end

section
variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) {W M : C} {V N : D} (e : V ≅ F.obj W) (t : M ≅ G.obj N)

private def adjHom : (W ⟶ M) ≃ (V ⟶ N) where
  toFun x := e.hom ≫ (adj.homEquiv W N).symm (x ≫ t.hom)
  invFun y := adj.homEquiv W N (e.inv ≫ y) ≫ t.inv
  left_inv x := by simp only [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv y := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

private lemma adjHom_post (s : M ⟶ M) (r : N ⟶ N) (h : s ≫ t.hom = t.hom ≫ G.map r)
    (x : W ⟶ M) : adjHom adj e t (x ≫ s) = adjHom adj e t x ≫ r := by
  change e.hom ≫ (adj.homEquiv W N).symm ((x ≫ s) ≫ t.hom) =
    (e.hom ≫ (adj.homEquiv W N).symm (x ≫ t.hom)) ≫ r
  rw [Category.assoc, h, ← Category.assoc x, adj.homEquiv_naturality_right_symm, Category.assoc]

private lemma adjHom_pre (s : W ⟶ W) (r : V ⟶ V) (h : e.hom ≫ F.map s = r ≫ e.hom)
    (x : W ⟶ M) : adjHom adj e t (s ≫ x) = r ≫ adjHom adj e t x := by
  change e.hom ≫ (adj.homEquiv W N).symm ((s ≫ x) ≫ t.hom) =
    r ≫ e.hom ≫ (adj.homEquiv W N).symm (x ≫ t.hom)
  rw [Category.assoc, adj.homEquiv_naturality_left_symm, ← Category.assoc, h, Category.assoc]

private lemma adjHom_add [Preadditive C] [Preadditive D] [F.Additive] (x y : W ⟶ M) :
    adjHom adj e t (x + y) = adjHom adj e t x + adjHom adj e t y := by
  simp only [adjHom, Equiv.coe_fn_mk, Adjunction.homEquiv_symm_apply,
    Preadditive.add_comp, Preadditive.comp_add, Functor.map_add]

end

section
variable (f : (point L).left ⟶ (point K).left) (n : ℤ)
    {M : DerivedCategory (PointMod ℓ K)} {N : DerivedCategory (PointMod ℓ L)}

private def gradedLinear (u : (shiftedUnit ℓ K n ⟶ M) ≃ (shiftedUnit ℓ L n ⟶ N))
    (ha : ∀ x y, u (x + y) = u x + u y)
    (hs : ∀ c x, u ((shiftFunctor _ n).map (pointScalar ℓ K c).asHom ≫ x) =
      (shiftFunctor _ n).map (pointScalar ℓ L c).asHom ≫ u x) :
    (gradedHom ℓ K n).obj M ≃ₗ[PadicAlgCl ℓ] (gradedHom ℓ L n).obj N where
  toEquiv := u
  map_add' x y := ha (gradedHomHom ℓ K x) (gradedHomHom ℓ K y)
  map_smul' c x := by
    change u (gradedHomHom ℓ K (c • x)) =
      gradedHomHom ℓ L (c • gradedHomMk ℓ L (u (gradedHomHom ℓ K x)))
    rw [gradedHomHom_smul, gradedHomHom_smul]
    exact hs c (gradedHomHom ℓ K x)

private def fromAdjunction {F : DerivedCategory (PointMod ℓ K) ⥤ DerivedCategory (PointMod ℓ L)}
    {G : DerivedCategory (PointMod ℓ L) ⥤ DerivedCategory (PointMod ℓ K)}
    (adj : F ⊣ G) [F.Additive] (e : shiftedUnit ℓ L n ≅ F.obj (shiftedUnit ℓ K n))
    (hs : ∀ c, e.hom ≫ F.map ((shiftFunctor _ n).map (pointScalar ℓ K c).asHom) =
      (shiftFunctor _ n).map (pointScalar ℓ L c).asHom ≫ e.hom)
    (u : M ≅ G.obj N) : (gradedHom ℓ K n).obj M ≃ₗ[PadicAlgCl ℓ] (gradedHom ℓ L n).obj N :=
  gradedLinear ℓ n (adjHom adj e u) (adjHom_add adj e u)
    (fun c ↦ adjHom_pre adj e u _ _ (hs c))

omit [Fact (ringChar K).Prime] [Fact (ringChar L).Prime] in
private lemma fromAdjunction_map
    {F : DerivedCategory (PointMod ℓ K) ⥤ DerivedCategory (PointMod ℓ L)}
    {G : DerivedCategory (PointMod ℓ L) ⥤ DerivedCategory (PointMod ℓ K)}
    (adj : F ⊣ G) [F.Additive] (e : shiftedUnit ℓ L n ≅ F.obj (shiftedUnit ℓ K n))
    (hs : ∀ c, e.hom ≫ F.map ((shiftFunctor _ n).map (pointScalar ℓ K c).asHom) =
      (shiftFunctor _ n).map (pointScalar ℓ L c).asHom ≫ e.hom)
    (u : M ≅ G.obj N) (s : M ⟶ M) (r : N ⟶ N) (h : s ≫ u.hom = u.hom ≫ G.map r)
    (x : (gradedHom ℓ K n).obj M) :
    fromAdjunction ℓ n adj e hs u (((gradedHom ℓ K n).map s).hom x) =
      ((gradedHom ℓ L n).map r).hom (fromAdjunction ℓ n adj e hs u x) :=
  adjHom_post adj e u s r h (gradedHomHom ℓ K x)

set_option Elab.async false in
set_option maxHeartbeats 950000 in
private def gradedEquiv (t : M ≅ R((f)_*⟦Λ⟧).obj N) :
    (gradedHom ℓ K n).obj M ≃ₗ[PadicAlgCl ℓ] (gradedHom ℓ L n).obj N :=
  letI := (derivedUpperStarLowerStarAdjunction Λ f).left_adjoint_additive
  fromAdjunction ℓ n (derivedUpperStarLowerStarAdjunction Λ f) (pullShift ℓ f n)
    (pullShift_scalar ℓ f n) t

omit [Fact (ringChar K).Prime] [Fact (ringChar L).Prime] in
set_option Elab.async false in
set_option maxHeartbeats 950000 in
private lemma gradedEquiv_map (t : M ≅ R((f)_*⟦Λ⟧).obj N) (s : M ⟶ M) (r : N ⟶ N)
    (h : s ≫ t.hom = t.hom ≫ R((f)_*⟦Λ⟧).map r) (x : (gradedHom ℓ K n).obj M) :
    gradedEquiv ℓ f n t (((gradedHom ℓ K n).map s).hom x) =
      ((gradedHom ℓ L n).map r).hom (gradedEquiv ℓ f n t x) :=
  letI := (derivedUpperStarLowerStarAdjunction Λ f).left_adjoint_additive
  fromAdjunction_map ℓ n (derivedUpperStarLowerStarAdjunction Λ f) (pullShift ℓ f n)
    (pullShift_scalar ℓ f n) t s r h x

end

end Scalars

/-! ### Transport of the compact unit and conjugacy -/
section Base
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

variable (b : Spec (.of L) ⟶ Spec (.of K)) [IsIso b]
  {X : Over (Spec (.of K))} {Y : Over (Spec (.of L))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance] finiteTypeMap quasiCompactMap separatedMap properMap properPoint

set_option maxHeartbeats 750000 in
private def pointStar : Dᵇc((point L).left)⟦Λ⟧ ⥤ Dᵇc((point K).left)⟦Λ⟧ := by
  have Q := boundedConstructibleLowerStar ℓ (toPoint ((Over.map b).obj (point L)))
  dsimp +instances only [Over.map_obj_left] at Q
  exact Q

set_option maxHeartbeats 700000 in
private def pushIso : pointPush ℓ b ≅ pointStar ℓ b :=
  boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ
    (toPoint ((Over.map b).obj (point L)))

variable (Y) in
set_option maxHeartbeats 800000 in
private def pushUnit : compactUnit ℓ ((Over.map b).obj Y) ≅
    (pointStar ℓ b).obj (compactUnit ℓ Y) :=
  ((splitIso ℓ b Y).app (𝟙_ _)).symm ≪≫ (pushIso ℓ b).app (compactUnit ℓ Y)

private lemma pushAux {C D : Type*} [Category C] [Category D] {A B : C ⥤ D}
    (e : A ≅ B) {U : D} {V : C} (i : U ≅ A.obj V) (s : U ⟶ U) (r : V ⟶ V)
    (h : s ≫ i.hom = i.hom ≫ A.map r) :
    s ≫ (i ≪≫ e.app V).hom = (i ≪≫ e.app V).hom ≫ B.map r := by
  rw [Iso.trans_hom, Iso.app_hom, ← Category.assoc, h, Category.assoc, e.hom.naturality,
    Category.assoc]

set_option maxHeartbeats 800000 in
private lemma pushUnit_map (g : Y ⟶ Y) [IsProper g.left] :
    compactUnitMap ℓ ((Over.map b).map g) ≫ (pushUnit ℓ b Y).hom =
      (pushUnit ℓ b Y).hom ≫ (pointStar ℓ b).map (compactUnitMap ℓ g) := by
  exact pushAux (pushIso ℓ b) ((splitIso ℓ b Y).app (𝟙_ _)).symm
    (compactUnitMap ℓ ((Over.map b).map g)) (compactUnitMap ℓ g) (pull_res ℓ b g)

variable (E : (Over.map b).obj Y ⟶ X) [IsIso E.left]

private def transport : compactUnit ℓ X ≅ (pointStar ℓ b).obj (compactUnit ℓ Y) :=
  have := isIso_compactUnitMap ℓ E
  asIso (compactUnitMap ℓ E) ≪≫ pushUnit ℓ b Y

private lemma transport_map (f : X ⟶ X) (g : Y ⟶ Y) [IsProper f.left] [IsProper g.left]
    (h : (Over.map b).map g ≫ E = E ≫ f) :
    compactUnitMap ℓ f ≫ (transport ℓ b E).hom =
      (transport ℓ b E).hom ≫ (pointStar ℓ b).map (compactUnitMap ℓ g) := by
  have key : compactUnitMap ℓ f ≫ compactUnitMap ℓ E =
      compactUnitMap ℓ E ≫ compactUnitMap ℓ ((Over.map b).map g) := by
    rw [← compactUnitMap_comp, ← compactUnitMap_comp]
    congr 1
    exact h.symm
  dsimp only [transport, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, key, Category.assoc, pushUnit_map, Category.assoc]

attribute [local instance 30000] smallDerived

private def baseMorphism : (point L).left ⟶ (point K).left :=
  (toPoint ((Over.map b).obj (point L))).left

set_option maxHeartbeats 750000 in
private def ambientTransport : (compactUnit ℓ X).obj ≅
    R((baseMorphism b)_*⟦Λ⟧).obj (compactUnit ℓ Y).obj :=
  (boundedConstructible _).ι.mapIso (transport ℓ b E)

set_option maxHeartbeats 750000 in
private lemma ambientTransport_map (f : X ⟶ X) (g : Y ⟶ Y) [IsProper f.left] [IsProper g.left]
    (h : (Over.map b).map g ≫ E = E ≫ f) :
    (compactUnitMap ℓ f).hom ≫ (ambientTransport ℓ b E).hom =
      (ambientTransport ℓ b E).hom ≫ R((baseMorphism b)_*⟦Λ⟧).map (compactUnitMap ℓ g).hom :=
  congrArg (fun u ↦ u.hom) (transport_map ℓ b E f g h)

set_option maxHeartbeats 900000 in
private lemma conjugacy (i : ℤ) :
    ∃ t : compactGroup ℓ X i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ Y i,
      ∀ (f : X ⟶ X) (g : Y ⟶ Y) [IsProper f.left] [IsProper g.left],
        g.left ≫ E.left = E.left ≫ f.left →
        ∀ v, t (compactMap ℓ i f v) = compactMap ℓ i g (t v) := by
  refine ⟨gradedEquiv ℓ (baseMorphism b) (-i) (ambientTransport ℓ b E), ?_⟩
  intro f g _ _ h v
  have h' : (Over.map b).map g ≫ E = E ≫ f := Over.OverMorphism.ext h
  exact gradedEquiv_map ℓ (baseMorphism b) (-i) (ambientTransport ℓ b E)
    (compactUnitMap ℓ f).hom (compactUnitMap ℓ g).hom (ambientTransport_map ℓ b E f g h') v

end Base
end CompactConjugacy

/-- Transport the compactly supported groups over isomorphic bases, simultaneously
intertwining all conjugate proper endomorphisms. -/
theorem compactConjugacy : CompactConjugacyStatement.{u} := by
  intro ℓ _ K L _ _ _ _ _ _ _ _ s X _ _ _ Y _ _ _ e he i
  let b := Spec.map (CommRingCat.ofHom s.toRingHom)
  have : IsIso (CommRingCat.ofHom s.toRingHom) := s.toCommRingCatIso.isIso_hom
  have : IsIso b := by unfold b; infer_instance
  let E : (Over.map b).obj Y ⟶ X := Over.homMk e.hom he
  have : IsIso E.left := e.isIso_hom
  exact CompactConjugacy.conjugacy ℓ b E i

end Langlands.Ngo.Counting

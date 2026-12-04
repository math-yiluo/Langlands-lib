import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverDescent
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Scalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ContinuousMapSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisActionModule
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GlobalSectionsComm

/-!
# Sections of a pro-étale module over an object of the site

A map from the regular module to the pullback along a weakly étale morphism is
an ordinary section over that object. The correspondence takes pullback of a
map out of the regular module to restriction of a section of the sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonObj Functor.LaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

-- The regular monoidal structure on abelian sheaves of the pinned package is not the one of the
-- condensed coefficient rings.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal

-- The pullback of module objects is used with the monoidal structure of the package's pullback
-- of condensed coefficient modules, in terms of which its section pullback is defined.
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullOplax

namespace Langlands.AlgebraicGeometry

private abbrev AbSh (X : Scheme.{u}) := Sheaf (ProEt.topology X) Ab.{u + 1}
private abbrev terminalAbSections (X : Scheme.{u}) :=
  Sheaf.ΓNatIsoSheafSections (ProEt.topology X) Ab.{u + 1} (ProEt.isTerminalMkId X)

/-- The value of a morphism out of the sheaf unit as an element of global sections. -/
private def abSectionVal {X : Scheme.{u}} {H : AbSh X} (s : 𝟙_ (AbSh X) ⟶ H) :
    (Sheaf.Γ (ProEt.topology X) Ab.{u + 1}).obj H :=
  (terminalAbSections X).inv.app H (Sheaf.unitHomEval (ProEt.mk (𝟙 X)) s)

private lemma abSectionVal_map {X : Scheme.{u}} {H K : AbSh X}
    (s : 𝟙_ (AbSh X) ⟶ H) (f : H ⟶ K) :
    abSectionVal (s ≫ f) = (Sheaf.Γ _ Ab.{u + 1}).map f (abSectionVal s) := by
  have h := (terminalAbSections X).inv.naturality f
  simp only [abSectionVal, Sheaf.unitHomEval_comp]
  exact ConcreteCategory.congr_hom h (Sheaf.unitHomEval (ProEt.mk (𝟙 X)) s)

private lemma natIso_inv_hom_id_app_apply {C : Type*} [Category C] {F G : C ⥤ Ab.{u + 1}}
    (e : F ≅ G) (K : C) (y : G.obj K) :
    e.hom.app K (e.inv.app K y) = y :=
  Iso.inv_hom_id_apply (e.app K) y

/-- Restricting a section over the terminal object to an object and back is the identity. -/
private lemma map_map_terminal_apply {X : Scheme.{u}} (G : AbSh X) {T : X.ProEt}
    (i : ProEt.mk (𝟙 X) ⟶ T) (t : T ⟶ ProEt.mk (𝟙 X)) (E : G.obj.obj (op (ProEt.mk (𝟙 X)))) :
    G.obj.map i.op (G.obj.map t.op E) = E := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    (ProEt.isTerminalMkId X).hom_ext (i ≫ t) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

set_option maxHeartbeats 1300000 in
private lemma abSectionVal_pullback {X Y : Scheme.{u}} (a : X ⟶ Y) {H : AbSh Y}
    (s : 𝟙_ (AbSh Y) ⟶ H) :
    (globalSectionsToUpperStar Ab.{u + 1} a).app H (abSectionVal s) =
      abSectionVal (ε (a)^*[Ab.{u + 1}] ≫ (a)^*[Ab.{u + 1}].map s) := by
  have h : s ≫ (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} a).unit.app H =
      ε (a)_*[Ab.{u + 1}] ≫
        (a)_*[Ab.{u + 1}].map (ε (a)^*[Ab.{u + 1}] ≫ (a)^*[Ab.{u + 1}].map s) := by
    have hε := NatTrans.IsMonoidal.unit
      (τ := (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} a).unit)
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp,
      Functor.LaxMonoidal.comp_ε] at hε
    calc
      s ≫ (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} a).unit.app H =
          (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} a).unit.app (𝟙_ (AbSh Y)) ≫
            (a)_*[Ab.{u + 1}].map ((a)^*[Ab.{u + 1}].map s) :=
        (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} a).unit.naturality s
      _ = _ := by
        rw [hε]
        simp only [Functor.map_comp, Category.assoc]
  rw [globalSectionsToUpperStar_app, ConcreteCategory.comp_apply, ← abSectionVal_map, h,
    globalSectionsLowerStarIso_hom_app_eq_sections]
  simp only [abSectionVal, terminalAbSections, Functor.comp_obj, ConcreteCategory.comp_apply,
    unitHomEval_ε_comp_lowerStar_map]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine congrArg (fun y ↦ ConcreteCategory.hom ((Sheaf.ΓNatIsoSheafSections (ProEt.topology X)
    Ab.{u + 1} (ProEt.isTerminalMkId X)).inv.app _) y) ?_
  refine (congrArg (fun y ↦ ConcreteCategory.hom (((a)^*[Ab.{u + 1}].obj H).obj.map _) y)
    (natIso_inv_hom_id_app_apply
      (Sheaf.ΓNatIsoSheafSections (ProEt.topology Y) Ab.{u + 1} (ProEt.isTerminalMkId Y))
      ((a)_*[Ab.{u + 1}].obj ((a)^*[Ab.{u + 1}].obj H)) _)).trans ?_
  exact map_map_terminal_apply _ _ _ _

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private abbrev CoeffMod (X : Scheme.{u}) := Mod (AbSh X) (condensedRingObj Λ X)

/-- The unit section of the coefficient ring, with target the underlying sheaf of the unit
module object, so that composites with maps out of the unit module are well typed. -/
private def moduleUnitSection (X : Scheme.{u}) :
    𝟙_ (AbSh X) ⟶ (𝟙_ (CoeffMod Λ X)).X :=
  η[condensedRingObj Λ X]

/-- The unit section is carried by pullback to the unit section. -/
private lemma moduleUnitSection_upperStar {X Y : Scheme.{u}} (a : X ⟶ Y) :
    moduleUnitSection Λ X ≫ (Functor.Monoidal.εIso (CondensedRing.upperStar Λ a)).hom.hom =
      ε (a)^*[Ab.{u + 1}] ≫ (a)^*[Ab.{u + 1}].map (moduleUnitSection Λ Y) ≫
        upperStarUnitHom Λ a (𝟙_ (CoeffMod Λ Y)) := by
  apply (cancel_mono (Functor.Monoidal.εIso (CondensedRing.upperStar Λ a)).inv.hom).1
  have e₂ : upperStarUnitHom Λ a (𝟙_ _) ≫
      (Functor.OplaxMonoidal.η (CondensedRing.upperStar Λ a)).hom = condensedPullbackHom Λ a :=
    extendUnitHom_η_upperStar Λ a
  rw [Category.assoc, ← Mod.comp_hom', Iso.hom_inv_id, Mod.id_hom', Category.comp_id,
    Category.assoc, Category.assoc, Functor.Monoidal.εIso_inv, e₂]
  have h₁ := IsMonHom.one_hom (condensedPullbackHom Λ a)
  rw [Functor.obj.η_def, Category.assoc] at h₁
  exact h₁.symm

/-- The rearrangement of composites used for the pullback of underlying sections, stated for
arbitrary morphisms so that it is applied by unification rather than by rewriting. -/
private lemma comp_chain_eq {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {O₀ O₁ O₂ O₃ O₄ O₅ : C} {A B B' B'' : D}
    (u : O₀ ⟶ O₁) (e : O₁ ⟶ O₂) (ms : O₂ ⟶ O₃) (ci : O₃ ⟶ O₄) (fi : O₄ ⟶ O₅)
    (ε₀ : O₀ ⟶ F.obj A) (uY : A ⟶ B) (U₁ : F.obj B ⟶ O₂) (sh : B ⟶ B') (U₂ : F.obj B' ⟶ O₃)
    (fa : O₃ ⟶ F.obj B') (fp : B' ⟶ B'') (uc : F.obj B'' ⟶ O₅) (fh : O₅ ⟶ O₄)
    (hU : u ≫ e = ε₀ ≫ F.map uY ≫ U₁) (hm : U₁ ≫ ms = F.map sh ≫ U₂)
    (hf : ci = fa ≫ F.map fp ≫ uc ≫ fh) (ha : U₂ ≫ fa = 𝟙 _) (hfi : fh ≫ fi = 𝟙 _) :
    u ≫ (e ≫ ms ≫ ci) ≫ fi = ε₀ ≫ F.map (uY ≫ sh ≫ fp) ≫ uc := by
  rw [hf, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hU, reassoc_of% hm, reassoc_of% ha, hfi]
  simp only [Category.comp_id]

private def moduleUnderlyingSection {X Y : Scheme.{u}} (p : Y ⟶ X) (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ Y) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    𝟙_ (AbSh Y) ⟶ (ProEtale.upperStar Ab.{u + 1} p).obj M.X :=
  moduleUnitSection Λ Y ≫ s.hom ≫ (upperStarForgetIso Λ p).inv.app M

set_option maxHeartbeats 600000 in
private lemma moduleUnderlyingSection_pull {X Y Z : Scheme.{u}}
    (p : Y ⟶ X) (a : Z ⟶ Y) (q : Z ⟶ X) (h : a ≫ p = q) (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ Y) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    moduleUnderlyingSection Λ q M (upperStarSectionMap Λ a h M s) =
      ε (a)^*[Ab.{u + 1}] ≫ (a)^*[Ab.{u + 1}].map (moduleUnderlyingSection Λ p M s) ≫
        (ProEtale.upperStarFactor Ab.{u + 1} h).inv.app M.X := by
  subst q
  have hf := forget_map_upperStarComp_inv_app Λ a p M
  change ((CondensedRing.upperStarComp Λ a p).inv.app M).hom = _ at hf
  have hU := moduleUnitSection_upperStar Λ a
  have ha : upperStarUnitHom Λ a ((CondensedRing.upperStar Λ p).obj M) ≫
      (upperStarForgetIso Λ a).inv.app ((CondensedRing.upperStar Λ p).obj M) = 𝟙 _ :=
    (upperStarForgetIso Λ a).hom_inv_id_app _
  simp only [moduleUnderlyingSection, upperStarSectionMap, eqToHom_refl, Category.comp_id,
    ProEtale.upperStarFactor_rfl, Mod.comp_hom']
  have key := comp_chain_eq (ProEtale.upperStar Ab.{u + 1} a)
    (moduleUnitSection Λ Z) (Functor.Monoidal.εIso (CondensedRing.upperStar Λ a)).hom.hom
    ((CondensedRing.upperStar Λ a).map s).hom ((CondensedRing.upperStarComp Λ a p).inv.app M).hom
    ((upperStarForgetIso Λ (a ≫ p)).inv.app M)
    (ε (a)^*[Ab.{u + 1}]) (moduleUnitSection Λ Y) (upperStarUnitHom Λ a (𝟙_ _)) s.hom
    (upperStarUnitHom Λ a ((CondensedRing.upperStar Λ p).obj M))
    ((upperStarForgetIso Λ a).inv.app ((CondensedRing.upperStar Λ p).obj M))
    ((upperStarForgetIso Λ p).inv.app M)
    ((ProEtale.upperStarComp Ab.{u + 1} a p).inv.app M.X)
    ((upperStarForgetIso Λ (a ≫ p)).hom.app M)
    hU (upperStarUnitHom_map_hom Λ a s) hf ha ((upperStarForgetIso Λ (a ≫ p)).hom_inv_id_app M)
  exact key

private lemma resOver_abSectionVal {X Y Z : Scheme.{u}} (p : Y ⟶ X) (a : Z ⟶ Y) (q : Z ⟶ X)
    (h : a ≫ p = q) (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ Y) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    (resOver Ab.{u + 1} a h).app M.X (abSectionVal (moduleUnderlyingSection Λ p M s)) =
      abSectionVal (moduleUnderlyingSection Λ q M (upperStarSectionMap Λ a h M s)) := by
  rw [resOver_app, ConcreteCategory.comp_apply, abSectionVal_pullback, ← abSectionVal_map,
    moduleUnderlyingSection_pull, Category.assoc]

section Cover

variable {X W : Scheme.{u}} (p : W ⟶ X) [WeaklyEtale p]

/-- The germ along the diagonal of the object `p` of the pro-étale site is an isomorphism. -/
private instance isIso_germ_diagLift_mk (H : AbSh X) :
    IsIso (germ Ab.{u + 1} p H (diagLift (ProEt.mk p))) :=
  isIso_germ_diagLift (A := Ab.{u + 1}) H (ProEt.mk p)

/-- The endomorphism of the object `p` of the pro-étale site of `X` given by a morphism
`a : W ⟶ W` over `X`. -/
def coverEndomorphism (a : W ⟶ W) (ha : a ≫ p = p) : ProEt.mk p ⟶ ProEt.mk p :=
  MorphismProperty.Over.homMk a ha

private def moduleCoverGerm (M : CoeffMod Λ X) :
    M.X.obj.obj (op (ProEt.mk p)) ≅
      (Sheaf.Γ (ProEt.topology W) Ab.{u + 1}).obj ((ProEtale.upperStar Ab.{u + 1} p).obj M.X) :=
  asIso (germ Ab.{u + 1} p M.X (diagLift (ProEt.mk p)))

private def postcomposeAbIso {U H K : AbSh X} (e : H ≅ K) :
    (U ⟶ H) ≃+ (U ⟶ K) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.add_comp _ _ _ f g e.hom

private def abIsoAddEquiv {U V : Ab.{u + 1}} (e : U ≅ V) : U ≃+ V :=
  AddEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)

/-- The correspondence between a map out of the regular module over `W` and a section over the
object `p : W ⟶ X` of the pro-étale site is additive. -/
def moduleCoverSectionAddEquiv (M : CoeffMod Λ X) :
    (𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) ≃+
      M.X.obj.obj (op (ProEt.mk p)) :=
  let H := (ProEtale.upperStar Ab.{u + 1} p).obj M.X
  (Mod.regularHomAddEquiv ((CondensedRing.upperStar Λ p).obj M)).trans
    ((postcomposeAbIso ((upperStarForgetIso Λ p).app M).symm).trans
      ((Sheaf.unitHomEvalAddEquiv (ProEt.isTerminalMkId W) H).trans
        ((abIsoAddEquiv ((terminalAbSections W).app H).symm).trans
          (abIsoAddEquiv (moduleCoverGerm Λ p M).symm))))

/-- A map from the regular module to `p^* M` is a section of `M` over `p`. -/
def moduleCoverSection (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    M.X.obj.obj (op (ProEt.mk p)) :=
  moduleCoverSectionAddEquiv Λ p M s

private lemma moduleCoverSection_apply (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    moduleCoverSection Λ p M s =
      (moduleCoverGerm Λ p M).inv (abSectionVal (moduleUnderlyingSection Λ p M s)) :=
  rfl

/-- The identification of module maps with sections over a weakly étale object is bijective. -/
theorem bijective_moduleCoverSection (M : CoeffMod Λ X) :
    Function.Bijective (moduleCoverSection Λ p M) :=
  (moduleCoverSectionAddEquiv Λ p M).bijective

set_option maxHeartbeats 1300000 in
/-- Precomposing a map from the regular module with multiplication corresponds
to the action of that coefficient on sections, provided the two coefficient
actions agree under pullback. -/
theorem moduleCoverSection_regularEnd (M : CoeffMod Λ X)
    (c : Γ (condensedRingObj Λ X)) (d : Γ (condensedRingObj Λ W))
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M)
    (hc : (Mod.sectionActRingHom ((CondensedRing.upperStar Λ p).obj M) d).asHom ≫
        (upperStarForgetIso Λ p).inv.app M =
      (upperStarForgetIso Λ p).inv.app M ≫
        (ProEtale.upperStar Ab.{u + 1} p).map (Mod.sectionActRingHom M c).asHom) :
    moduleCoverSection Λ p M ((Mod.regularEndRingHom d).asHom ≫ s) =
      ((Mod.sectionActRingHom M c).asHom.hom.app (op (ProEt.mk p)))
        (moduleCoverSection Λ p M s) := by
  have h := Mod.one_comp_regularLift_comp_hom d.hom s
  change moduleUnitSection Λ W ≫ ((Mod.regularEndRingHom d).asHom ≫ s).hom =
    (moduleUnitSection Λ W ≫ s.hom) ≫
      (Mod.sectionActRingHom ((CondensedRing.upperStar Λ p).obj M) d).asHom at h
  have h₀ : moduleUnderlyingSection Λ p M ((Mod.regularEndRingHom d).asHom ≫ s) =
      moduleUnderlyingSection Λ p M s ≫
        (ProEtale.upperStar Ab.{u + 1} p).map (Mod.sectionActRingHom M c).asHom := by
    change moduleUnitSection Λ W ≫ ((Mod.regularEndRingHom d).asHom ≫ s).hom ≫
        (upperStarForgetIso Λ p).inv.app M =
      (moduleUnitSection Λ W ≫ s.hom ≫ (upperStarForgetIso Λ p).inv.app M) ≫
        (ProEtale.upperStar Ab.{u + 1} p).map (Mod.sectionActRingHom M c).asHom
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (upperStarForgetIso Λ p).inv.app M) h).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((moduleUnitSection Λ W ≫ s.hom) ≫ ·) hc).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (moduleUnitSection Λ W ≫ ·) (Category.assoc _ _ _).symm)
  apply (ConcreteCategory.bijective_of_isIso (moduleCoverGerm Λ p M).hom).1
  have h₁ := ConcreteCategory.congr_hom
    (germ_naturality (A := Ab.{u + 1}) (g := p) (Mod.sectionActRingHom M c).asHom
      (diagLift (ProEt.mk p)))
    (moduleCoverSection Λ p M s)
  change ((Mod.sectionActRingHom M c).asHom.hom.app (op (ProEt.mk p)) ≫
      (moduleCoverGerm Λ p M).hom) _ =
    ((moduleCoverGerm Λ p M).hom ≫ (Sheaf.Γ _ Ab.{u + 1}).map
      ((ProEtale.upperStar Ab.{u + 1} p).map (Mod.sectionActRingHom M c).asHom)) _ at h₁
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₁
  rw [h₁, moduleCoverSection_apply, moduleCoverSection_apply, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, h₀, abSectionVal_map]

private lemma germ_moduleCoverSection (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    germ Ab.{u + 1} p M.X (diagLift (ProEt.mk p)) (moduleCoverSection Λ p M s) =
      abSectionVal (moduleUnderlyingSection Λ p M s) :=
  (moduleCoverGerm Λ p M).inv_hom_id_apply _

private lemma germ_map_moduleCoverSection (a : W ⟶ W) (ha : a ≫ p = p) (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    germ Ab.{u + 1} p M.X (diagLift (ProEt.mk p))
        (M.X.obj.map (coverEndomorphism p a ha).op
          (moduleCoverSection Λ p M s)) =
      (resOver Ab.{u + 1} a ha).app M.X (abSectionVal (moduleUnderlyingSection Λ p M s)) := by
  have hg := ConcreteCategory.congr_hom (map_comp_germ_diagLift Ab.{u + 1} M.X
    (coverEndomorphism p a ha)) (moduleCoverSection Λ p M s)
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hg.trans ?_)
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  exact congrArg (fun y ↦ ConcreteCategory.hom ((resOver Ab.{u + 1} a ha).app M.X) y)
    (germ_moduleCoverSection Λ p M s)

/-- Restricting a section along an endomorphism `a` of the object `p : W ⟶ X` of the pro-étale
site corresponds to pulling back the map out of the regular module along `a`. -/
theorem moduleCoverSection_restrict (a : W ⟶ W) (ha : a ≫ p = p) (M : CoeffMod Λ X)
    (s : 𝟙_ (CoeffMod Λ W) ⟶ (CondensedRing.upperStar Λ p).obj M) :
    M.X.obj.map (coverEndomorphism p a ha).op
        (moduleCoverSection Λ p M s) =
      moduleCoverSection Λ p M (upperStarSectionMap Λ a ha M s) := by
  have h₁ := germ_map_moduleCoverSection Λ p a ha M s
  rw [resOver_abSectionVal, ← germ_moduleCoverSection] at h₁
  exact (ConcreteCategory.bijective_of_isIso (germ Ab.{u + 1} p M.X (diagLift (ProEt.mk p)))).1 h₁

end Cover

end Langlands.AlgebraicGeometry

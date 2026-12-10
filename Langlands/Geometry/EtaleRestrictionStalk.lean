import Langlands.Geometry.EtalePullback
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Filtered.Final
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Stalks of the restriction of an étale sheaf along an étale morphism

For an étale morphism `f : Y ⟶ X` and a geometric point `t : Spec Ω ⟶ Y` with `Ω` separably
closed, composition with `f` sends the étale neighbourhoods of `t` to étale neighbourhoods of
`t ≫ f`, and this functor is initial (`elementsMap_initial`): a neighbourhood `W` of `t ≫ f` is
reached from the neighbourhood `W ×_X Y` of `t`. Hence the stalk at `t` of the restriction of a
sheaf along `f` is the stalk at `t ≫ f` (`restrictionSheafFiberIso`), and a sheaf of modules whose
restriction to an étale neighbourhood is constant with value `M` has stalk isomorphic to `M` at
every geometric point through that neighbourhood (`nonempty_sheafFiber_iso_of_restriction_iso`).
-/

noncomputable section

namespace Langlands.Geometry.EtaleRestrictionStalk

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Y)

/-- Composition with `f` sends geometric neighbourhoods of `t` to geometric neighbourhoods
of `t ≫ f`. -/
def elementsMap : (Scheme.pointSmallEtale t).fiber.Elements ⥤
    (Scheme.pointSmallEtale (t ≫ f)).fiber.Elements where
  obj c := Functor.elementsMk (Scheme.pointSmallEtale (t ≫ f)).fiber
    ((EtalePullback.siteMap f).obj c.obj)
    (Over.homMk (U := Over.mk (t ≫ f))
      (V := (Scheme.Etale.forget X).obj ((EtalePullback.siteMap f).obj c.obj))
      (c.val : Over.mk t ⟶ (Scheme.Etale.forget Y).obj c.obj).left (by
        have h := Over.w (c.val : Over.mk t ⟶ (Scheme.Etale.forget Y).obj c.obj)
        dsimp at h ⊢
        rw [← Category.assoc, h]))
  map {c d} g := Functor.Elements.homMk ((EtalePullback.siteMap f).map g.hom) (by
    have h := congrArg CommaMorphism.left g.map_val
    refine Over.OverMorphism.ext ?_
    dsimp at h ⊢
    exact h)

/-- The étale `Y`-scheme `W ×_X Y` attached to an étale `X`-scheme `W`. -/
abbrev basePullback (W : X.Etale) : Y.Etale :=
  Scheme.Etale.mk (pullback.snd W.hom f)

/-- The projection `W ×_X Y ⟶ W`, as a morphism of étale `X`-schemes. -/
def basePullbackFst (W : X.Etale) : (EtalePullback.siteMap f).obj (basePullback f W) ⟶ W :=
  MorphismProperty.Over.homMk (pullback.fst W.hom f) pullback.condition

/-- A geometric neighbourhood of `t ≫ f` in `W` lifts to `W ×_X Y`. -/
def basePullbackPoint (d : (Scheme.pointSmallEtale (t ≫ f)).fiber.Elements) :
    (Scheme.pointSmallEtale t).fiber.obj (basePullback f d.obj) :=
  Over.homMk (U := Over.mk t) (V := (Scheme.Etale.forget Y).obj (basePullback f d.obj))
    (pullback.lift (d.val : Over.mk (t ≫ f) ⟶ (Scheme.Etale.forget X).obj d.obj).left t
      (Over.w (d.val : Over.mk (t ≫ f) ⟶ (Scheme.Etale.forget X).obj d.obj)))
    (by simp)

/-- The neighbourhoods `W ×_X Y` of `t` show that composition with `f` is initial among the
étale neighbourhoods of `t ≫ f`. -/
instance elementsMap_initial : (elementsMap f t).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro d
    refine ⟨Functor.elementsMk _ (basePullback f d.obj) (basePullbackPoint f t d),
      ⟨Functor.Elements.homMk (basePullbackFst f d.obj) ?_⟩⟩
    refine Over.OverMorphism.ext ?_
    simp [elementsMap, basePullbackFst, basePullbackPoint]
    exact pullback.lift_fst _ _ _
  · intro d c s s'
    let b : ∀ (σ : (elementsMap f t).obj c ⟶ d),
        c ⟶ Functor.elementsMk _ (basePullback f d.obj) (basePullbackPoint f t d) := fun σ =>
      Functor.Elements.homMk (MorphismProperty.Over.homMk
        (pullback.lift σ.hom.left c.obj.hom (Over.w ((Scheme.Etale.forget X).map σ.hom)))
        (pullback.lift_snd _ _ _)) (by
          have h := congrArg CommaMorphism.left σ.map_val
          refine Over.OverMorphism.ext ?_
          dsimp [elementsMap, basePullbackPoint] at h ⊢
          refine pullback.hom_ext ?_ ?_
          · simp only [Category.assoc]
            erw [pullback.lift_fst, pullback.lift_fst]
            exact h
          · simp only [Category.assoc]
            erw [pullback.lift_snd, pullback.lift_snd]
            exact Over.w (c.val : Over.mk t ⟶ (Scheme.Etale.forget Y).obj c.obj))
    refine ⟨IsCofiltered.eq (b s) (b s'), IsCofiltered.eqHom (b s) (b s'), ?_⟩
    have key : ∀ σ : (elementsMap f t).obj c ⟶ d,
        (b σ).hom.left ≫ pullback.fst d.obj.hom f = σ.hom.left := fun σ =>
      pullback.lift_fst _ _ _
    have h := congrArg (fun φ : IsCofiltered.eq (b s) (b s') ⟶ _ => φ.hom.left)
      (IsCofiltered.eq_condition (b s) (b s'))
    change (IsCofiltered.eqHom (b s) (b s')).hom.left ≫ (b s).hom.left =
      (IsCofiltered.eqHom (b s) (b s')).hom.left ≫ (b s').hom.left at h
    refine Functor.Elements.hom_ext ?_
    refine MorphismProperty.Over.Hom.ext ?_
    change (IsCofiltered.eqHom (b s) (b s')).hom.left ≫ s.hom.left =
      (IsCofiltered.eqHom (b s) (b s')).hom.left ≫ s'.hom.left
    rw [← key s, ← key s', reassoc_of% h]

variable (A : Type*) [Category A] [HasColimitsOfSize.{u, u} A]

/-- The stalk at `t` of the restriction along `f` is the stalk at `t ≫ f`. -/
def restrictionSheafFiberIso :
    EtalePullback.restriction f A ⋙ (Scheme.pointSmallEtale t).sheafFiber ≅
      (Scheme.pointSmallEtale (t ≫ f)).sheafFiber :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ A ⋙ (Functor.whiskeringLeft _ _ A).obj
      (Functor.Elements.π (Scheme.pointSmallEtale (t ≫ f)).fiber).op)
    (Functor.Final.colimIso (elementsMap f t).op)

theorem toPresheafFiber_restrictionSheafFiberIso_hom (F : Sheaf X.smallEtaleTopology A)
    (V : Y.Etale) (v : (Scheme.pointSmallEtale t).fiber.obj V) :
    (Scheme.pointSmallEtale t).toPresheafFiber V v ((EtalePullback.restriction f A).obj F).obj ≫
        (restrictionSheafFiberIso f t A).hom.app F =
      (Scheme.pointSmallEtale (t ≫ f)).toPresheafFiber ((EtalePullback.siteMap f).obj V)
        ((elementsMap f t).obj ((Scheme.pointSmallEtale t).fiber.elementsMk V v)).val F.obj :=
  Functor.Final.ι_colimitIso_hom (elementsMap f t).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (t ≫ f)).fiber).op ⋙ F.obj)
    (op ((Scheme.pointSmallEtale t).fiber.elementsMk V v))

/-- If the restriction of a sheaf of modules to an étale neighbourhood is constant with value
`M`, then its stalk at every geometric point through that neighbourhood is isomorphic to `M`. -/
theorem nonempty_sheafFiber_iso_of_restriction_iso {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R)) (U : Z.Etale) (M : ModuleCat.{u} R)
    (e : (EtalePullback.restriction U.hom (ModuleCat.{u} R)).obj F ≅
      (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (s : Spec (.of Ω') ⟶ Z)
    (hs : s default ∈ Set.range U.hom.base) :
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj F ≅ M) := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨l, rfl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom s y hy
  exact ⟨((restrictionSheafFiberIso U.hom l _).app F).symm ≪≫
    (Scheme.pointSmallEtale l).sheafFiber.mapIso e ≪≫
    (Scheme.pointSmallEtale l).sheafFiberConstantSheafIso M⟩

end Langlands.Geometry.EtaleRestrictionStalk

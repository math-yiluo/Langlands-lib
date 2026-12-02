import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison
import WeilConjectures.AlgebraicGeometry.GeometricPointFieldExtensionIso
import WeilConjectures.SixFunctors.Finite.Stalk

/-!
# Stalks of finite étale direct images at separably closed geometric points

Let `g : W ⟶ S` be étale, `Ω` a separably closed field and `ι : Ω →+* Ω'` a field embedding.
Every lift to `W` of the geometric point `Spec Ω' ⟶ Spec Ω ⟶ S` factors uniquely through
`Spec ι : Spec Ω' ⟶ Spec Ω` (`exists_lift_of_comp_specMap`, `bijective_specMap_comp_lift`).
This file uses this to carry two facts about stalks of étale sheaves from geometric points with
algebraically closed residue field to geometric points with separably closed residue field.

* A morphism `a : Spec Ω' ⟶ Spec Ω` with `a ≫ s = s'` between geometric points of `S` induces maps
  of stalks from `s` to `s'` (`precompHom`); for `a = Spec ι` with `Ω` separably closed these are
  bijective (`bijective_precompHom_apply`).
* For a finite étale morphism `f : X ⟶ Y` and a geometric point `y : Spec Ω ⟶ Y` with `Ω`
  separably closed, the stalk of `f_* G` at `y` is the product of the stalks of `G` at the
  geometric points of `X` over `y` (`bijective_stalkRestrict`). For `Ω` algebraically closed
  this is `Etale.stalkIsoPi` of `WeilConjectures.SixFunctors.Finite.Stalk`
  (`bijective_stalkRestrict_of_isAlgClosed`); the general case follows by passing to an
  algebraic closure of `Ω` through the maps along `Spec ι`.

## Main definitions

* `precompHom a h`: the morphism of geometric points `pointSmallEtale s' ⟶ pointSmallEtale s`
  given by `Scheme.pointSmallEtalePrecomp s a` with the source point named by `h : a ≫ s = s'`.
* `stalkRestrict f y t A G`: the restriction of germs of `f_* G` at `y` to germs of `G` at a
  geometric point `t` of `X` over `y`. For any morphism `f`, this extends the construction
  `Etale.stalkRestrict` of `WeilConjectures.SixFunctors.Finite.Stalk` from algebraically closed
  to separably closed point fields.

## Main results

* `exists_lift_of_comp_specMap`, `bijective_specMap_comp_lift`: lifts along étale morphisms
  factor through `Spec ι`.
* `isIso_precompHom`, `bijective_precompHom_apply`: the maps along `Spec ι` are isomorphisms.
* `precompHom_comp_apply`, `precompHom_id_apply`: functoriality of the maps of stalks.
* `stalkRestrict_precompHom_apply`: restriction of germs commutes with the maps along `a`.
* `bijective_stalkRestrict`: the stalk of a finite étale direct image at a separably closed
  geometric point is the product of the stalks over it.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace Langlands.Geometry.SeparableFiniteEtaleStalk

section Lifts

variable {S W : Scheme.{u}} (g : W ⟶ S) [Etale g] {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω]
  [Field Ω'] (ι : Ω →+* Ω') (s : Spec (.of Ω) ⟶ S)

/-- A lift `Spec Ω' ⟶ W` along an étale `g : W ⟶ S` of the geometric point
`Spec Ω' ⟶ Spec Ω ⟶ S`, with `Ω` separably closed, factors through `Spec Ω' ⟶ Spec Ω`. -/
theorem exists_lift_of_comp_specMap (y : Spec (.of Ω') ⟶ W)
    (hy : y ≫ g = Spec.map (CommRingCat.ofHom ι) ≫ s) :
    ∃ x : Spec (.of Ω) ⟶ W, x ≫ g = s ∧ Spec.map (CommRingCat.ofHom ι) ≫ x = y := by
  let _ : Algebra Ω Ω' := ι.toAlgebra
  let P : (Spec (.of Ω)).Etale := Scheme.Etale.mk (pullback.snd g s)
  let y' : Spec (.of Ω') ⟶ P.left := pullback.lift y (Spec.map (CommRingCat.ofHom ι)) hy
  have hy' : y' ≫ P.hom = specAlgebraMap Ω Ω' := pullback.lift_snd _ _ _
  obtain ⟨z, hz⟩ := exists_specAlgebraMap_comp_eq (Ks := Ω) P y' hy'
  obtain ⟨z, hz⟩ : ∃ z : Spec (.of Ω) ⟶ pullback g s,
      Spec.map (CommRingCat.ofHom ι) ≫ z = pullback.lift y (Spec.map (CommRingCat.ofHom ι)) hy :=
    ⟨z, hz⟩
  clear_value P y'
  have hz2 : z ≫ pullback.snd g s = 𝟙 _ := by
    apply specMap_comp_injective ι
    dsimp only
    rw [← Category.assoc, hz, Category.comp_id, pullback.lift_snd]
  refine ⟨z ≫ pullback.fst g s, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hz2, Category.id_comp]
  · rw [← Category.assoc, hz, pullback.lift_fst]

/-- Precomposition with `Spec Ω' ⟶ Spec Ω` is a bijection from the lifts of `s` along an étale
morphism `g` to the lifts of `Spec Ω' ⟶ Spec Ω ⟶ S`. -/
theorem bijective_specMap_comp_lift :
    Function.Bijective (fun x : {x : Spec (.of Ω) ⟶ W // x ≫ g = s} ↦
      (⟨Spec.map (CommRingCat.ofHom ι) ≫ x.1, by rw [Category.assoc, x.2]⟩ :
        {y : Spec (.of Ω') ⟶ W // y ≫ g = Spec.map (CommRingCat.ofHom ι) ≫ s})) := by
  refine ⟨fun x₁ x₂ h ↦ Subtype.ext (specMap_comp_injective ι W (congrArg Subtype.val h)),
    fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := exists_lift_of_comp_specMap g ι s y.1 y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end Lifts

section PointHom

variable {S : Scheme.{u}} {Ω Ω' Ω'' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  [Field Ω''] [IsSepClosed Ω''] {s : Spec (.of Ω) ⟶ S} {s' : Spec (.of Ω') ⟶ S}
  {s'' : Spec (.of Ω'') ⟶ S}

/-- The morphism of geometric points `pointSmallEtale s' ⟶ pointSmallEtale s` given by a morphism
`a : Spec Ω' ⟶ Spec Ω` with `a ≫ s = s'`: on fibre functors it sends a lift `x` of `s` to the lift
`a ≫ x` of `s'`. -/
def precompHom (a : Spec (.of Ω') ⟶ Spec (.of Ω)) (h : a ≫ s = s') :
    pointSmallEtale s' ⟶ pointSmallEtale s where
  hom :=
    { app U := ↾fun x ↦
        let lift := (pointSmallEtalePrecomp s a).hom.app U x
        Over.homMk lift.left (lift.w.trans h)
      naturality U V f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Over.OverMorphism.ext
        exact (Category.assoc _ _ _).symm }

/-- `precompHom a h` sends a lift `x` of `s` to the lift `a ≫ x` of `s'`. -/
@[simp]
lemma precompHom_hom_app_left (a : Spec (.of Ω') ⟶ Spec (.of Ω)) (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) :
    ((precompHom a h).hom.app U x).left = a ≫ x.left :=
  rfl

/-- At the composite point the wrapper agrees with the point morphism it uses. -/
private theorem precompHom_rfl (a : Spec (.of Ω') ⟶ Spec (.of Ω)) :
    precompHom a (rfl : a ≫ s = a ≫ s) = pointSmallEtalePrecomp s a := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  exact Over.OverMorphism.ext rfl

/-- Precomposition with `Spec ι`, for a field embedding `ι : Ω →+* Ω'` with `Ω` separably closed,
is an isomorphism of geometric points. -/
instance isIso_precompHom (ι : Ω →+* Ω') (h : Spec.map (CommRingCat.ofHom ι) ≫ s = s') :
    IsIso (precompHom _ h) := by
  subst s'
  rw [precompHom_rfl]
  let e := GrothendieckTopology.Point.isoMk
    (asIso (pointSmallEtalePrecomp s (Spec.map (CommRingCat.ofHom ι))).hom)
  change IsIso e.inv
  infer_instance

variable {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]

/-- The map of stalks given by `precompHom a h` sends the germ of a section at the point `x`
over `U` to the germ of the same section at the point `a ≫ x`. -/
@[reassoc (attr := simp)]
lemma toPresheafFiber_precompHom (a : Spec (.of Ω') ⟶ Spec (.of Ω)) (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) (P : S.Etaleᵒᵖ ⥤ A) :
    (pointSmallEtale s).toPresheafFiber U x P ≫
        (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a h)).app P =
      (pointSmallEtale s').toPresheafFiber U ((precompHom a h).hom.app U x) P := by
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

/-- The maps of stalks given by an isomorphism of geometric points are isomorphisms. -/
instance isIso_presheafFiber_of_isIso {Φ Ψ : (smallEtaleTopology S).Point} (e : Φ ⟶ Ψ) [IsIso e] :
    IsIso (GrothendieckTopology.Point.Hom.presheafFiber e (A := A)) :=
  ⟨⟨GrothendieckTopology.Point.Hom.presheafFiber (inv e), by
    rw [← GrothendieckTopology.Point.Hom.presheafFiber_comp, IsIso.inv_hom_id,
      GrothendieckTopology.Point.Hom.presheafFiber_id], by
    rw [← GrothendieckTopology.Point.Hom.presheafFiber_comp, IsIso.hom_inv_id,
      GrothendieckTopology.Point.Hom.presheafFiber_id]⟩⟩

section Elementwise

variable (Λ : Type (u + 1)) [Ring Λ]

/-- `toPresheafFiber_precompHom` on elements, for presheaves of modules. -/
lemma precompHom_apply (a : Spec (.of Ω') ⟶ Spec (.of Ω)) (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (z : P.obj (op U)) :
    (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a h)).app P
        ((pointSmallEtale s).toPresheafFiber U x P z) =
      (pointSmallEtale s').toPresheafFiber U ((precompHom a h).hom.app U x) P z :=
  ConcreteCategory.congr_hom (toPresheafFiber_precompHom a h U x P) z

/-- The maps of stalks given by precomposition compose: following the map given by `a` with the
map given by `b` is the map given by `b ≫ a`. -/
lemma precompHom_comp_apply (a : Spec (.of Ω') ⟶ Spec (.of Ω)) (b : Spec (.of Ω'') ⟶ Spec (.of Ω'))
    (c : Spec (.of Ω'') ⟶ Spec (.of Ω)) (ha : a ≫ s = s') (hb : b ≫ s' = s'')
    (hc : b ≫ a = c) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (p : ToType ((pointSmallEtale s).presheafFiber.obj P)) :
    (GrothendieckTopology.Point.Hom.presheafFiber (precompHom b hb)).app P
        ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom a ha)).app P p) =
      (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom c (by rw [← hc, Category.assoc, ha, hb]))).app P p := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, x, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective p
  rw [precompHom_apply, precompHom_apply, precompHom_apply]
  have hx : (precompHom b hb).hom.app V ((precompHom a ha).hom.app V x) =
      (precompHom c (by rw [← hc, Category.assoc, ha, hb])).hom.app V x :=
    Over.OverMorphism.ext (by simp only [precompHom_hom_app_left, ← hc, Category.assoc])
  rw [hx]

/-- The map of stalks given by the identity of `Spec Ω` is the identity. -/
lemma precompHom_id_apply (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (p : ToType ((pointSmallEtale s).presheafFiber.obj P)) :
    (GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom (𝟙 (Spec (.of Ω))) (Category.id_comp s))).app P p = p := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, x, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective p
  rw [precompHom_apply]
  have hx : (precompHom (𝟙 _) (Category.id_comp s)).hom.app V x = x :=
    Over.OverMorphism.ext (by rw [precompHom_hom_app_left, Category.id_comp])
  rw [hx]

/-- The maps of stalks given by precomposition with `Spec ι`, for a field embedding
`ι : Ω →+* Ω'` with `Ω` separably closed, are bijective. -/
lemma bijective_precompHom_apply (ι : Ω →+* Ω') (h : Spec.map (CommRingCat.ofHom ι) ≫ s = s')
    (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ) :
    Function.Bijective
      ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom _ h)).app P) :=
  ConcreteCategory.bijective_of_isIso _

end Elementwise

end PointHom

section Restrict

open Scheme.Hom Scheme.Hom.SplitNbhd

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y) (t : f.GeometricFiber y)

/-- The pointed étale neighbourhood `(U ×_Y X, (u, t))` of the geometric point `t` of `X`
obtained from a pointed étale neighbourhood `(U, u)` of `y`, functorially. This is the
construction `Etale.baseChangeNbhd` of `WeilConjectures.SixFunctors.Finite.Stalk`, whose
statement there assumes `Ω` algebraically closed, for a separably closed `Ω`. -/
@[simps!]
def baseChangeNbhd : Nbhd y ⥤ (pointSmallEtale t.1).fiber.Elements where
  obj c := Functor.elementsMk _ (f.Etale.obj c.1)
    (CategoryTheory.Over.homMk (basePt f c t) (basePt_snd f c t))
  map g := Functor.Elements.homMk (f.Etale.map g.val)
    (CategoryTheory.Over.OverMorphism.ext (basePt_comp_etale_map_left f g t))
  map_id _ := Functor.Elements.hom_ext (f.Etale.map_id _)
  map_comp _ _ := Functor.Elements.hom_ext (f.Etale.map_comp _ _)

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  (G : Sheaf X.smallEtaleTopology A)

/-- The restriction of germs at `y` of `f_* G` to germs at a geometric point `t` of `X` over `y`:
a section of `G` over `U ×_Y X` is a section over the pointed étale neighbourhood
`(U ×_Y X, (u, t))` of `t`. This is the definition of `Etale.stalkRestrict` of
`WeilConjectures.SixFunctors.Finite.Stalk`, extended from algebraically closed to separably closed
point fields. The construction allows any morphism `f`. -/
def stalkRestrict :
    (pointSmallEtale y).sheafFiber.obj ((Etale.lowerStar A f).obj G) ⟶
      (pointSmallEtale t.1).sheafFiber.obj G :=
  colimit.pre ((Functor.Elements.π (pointSmallEtale t.1).fiber).op ⋙ G.obj)
    (baseChangeNbhd f y t).op

/-- `stalkRestrict` on the germ of a section over `(U, u)`: it is the germ of the same section at
the pointed étale neighbourhood `(U ×_Y X, (u, t))` of `t`. -/
@[reassoc (attr := simp)]
lemma toPresheafFiber_stalkRestrict (c : Nbhd y) :
    (pointSmallEtale y).toPresheafFiber c.1 c.2 ((Etale.lowerStar A f).obj G).obj ≫ stalkRestrict f y t A G =
      (pointSmallEtale t.1).toPresheafFiber (f.Etale.obj c.1)
        ((baseChangeNbhd f y t).obj c).2 G.obj :=
  colimit.ι_pre ((Functor.Elements.π (pointSmallEtale t.1).fiber).op ⋙ G.obj)
    (baseChangeNbhd f y t).op (op c)

variable {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (a : Spec (.of Ω') ⟶ Spec (.of Ω))
  {y' : Spec (.of Ω') ⟶ Y} (h : a ≫ y = y') (t' : f.GeometricFiber y') (ht : a ≫ t.1 = t'.1)

include ht in
/-- The point `(a ≫ u, a ≫ t)` of `U ×_Y X` is `a` followed by the point `(u, t)`. -/
lemma basePt_precompHom (c : Nbhd y) :
    basePt f (Functor.elementsMk _ c.1 ((precompHom a h).hom.app c.1 c.2)) t' =
      a ≫ basePt f c t := by
  apply pullback.hom_ext
  · rw [basePt_fst, Category.assoc, basePt_fst]
    exact precompHom_hom_app_left a h c.1 c.2
  · rw [basePt_snd, Category.assoc, basePt_snd, ht]

set_option backward.isDefEq.respectTransparency false in
/-- **Restriction of germs commutes with precomposition.** For `a : Spec Ω' ⟶ Spec Ω`, restricting
a germ of `f_* G` at `y` to `t` and moving it along `a` is the same as moving it along `a` to
`a ≫ y` and restricting it to `a ≫ t`. -/
lemma presheafFiber_precompHom_stalkRestrict :
    (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a h)).app
        ((Etale.lowerStar A f).obj G).obj ≫ stalkRestrict f y' t' A G =
      stalkRestrict f y t A G ≫
        (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a ht)).app G.obj := by
  ext W w
  rw [toPresheafFiber_precompHom_assoc, ← Category.assoc,
    toPresheafFiber_stalkRestrict f y t A G (Functor.elementsMk _ W w),
    toPresheafFiber_precompHom]
  have := toPresheafFiber_stalkRestrict f y' t' A G
    (Functor.elementsMk _ W ((precompHom a h).hom.app W w))
  refine this.trans ?_
  congr 1
  apply Over.OverMorphism.ext
  rw [precompHom_hom_app_left]
  exact basePt_precompHom f y t a h t' ht (Functor.elementsMk _ W w)

end Restrict

section Decomposition

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type (u + 1)) [CommRing Λ]
  (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))

/-- `presheafFiber_precompHom_stalkRestrict` on elements. -/
lemma stalkRestrict_precompHom_apply {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
    [IsSepClosed Ω'] (y : Spec (.of Ω) ⟶ Y) (t : f.GeometricFiber y)
    (a : Spec (.of Ω') ⟶ Spec (.of Ω)) {y' : Spec (.of Ω') ⟶ Y} (h : a ≫ y = y')
    (t' : f.GeometricFiber y') (ht : a ≫ t.1 = t'.1)
    (v : ToType ((pointSmallEtale y).sheafFiber.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G))) :
    stalkRestrict f y' t' (ModuleCat.{u + 1} Λ) G
        ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom a h)).app
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G).obj v) =
      (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a ht)).app G.obj
        (stalkRestrict f y t (ModuleCat.{u + 1} Λ) G v) :=
  ConcreteCategory.congr_hom
    (presheafFiber_precompHom_stalkRestrict f y t (ModuleCat.{u + 1} Λ) G a h t' ht) v

variable [IsFinite f]

/-- At a geometric point with algebraically closed residue field, the stalk of `f_* G` is the
product of the stalks of `G` at the geometric points over it, through `stalkRestrict`. -/
theorem bijective_stalkRestrict_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) :
    Function.Bijective
      (fun (v : ToType ((pointSmallEtale y).sheafFiber.obj
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G))) (t : f.GeometricFiber y) ↦
        stalkRestrict f y t (ModuleCat.{u + 1} Λ) G v) := by
  let e := Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) f y G ≪≫ ModuleCat.piIsoPi.{u + 1, u, u + 1} _
  have he : (fun (v : ToType ((pointSmallEtale y).sheafFiber.obj
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G))) (t : f.GeometricFiber y) ↦
        stalkRestrict f y t (ModuleCat.{u + 1} Λ) G v) = e.hom := by
    funext v t
    have := ModuleCat.piIsoPi_hom_ker_subtype_apply.{u + 1, u, u + 1}
      (fun t : f.GeometricFiber y ↦ (pointSmallEtale t.1).sheafFiber.obj G) t
      ((Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) f y G).hom v)
    simp only [Etale.stalkIsoPi_hom] at this
    refine Eq.trans ?_ this.symm
    rw [← ConcreteCategory.comp_apply, Pi.lift_comp_π]
    rfl
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

variable [Etale f] in
/-- **The stalk of a finite étale direct image at a separably closed point.** For a finite étale
morphism `f : X ⟶ Y` and a geometric point `y : Spec Ω ⟶ Y` with `Ω` separably closed, the stalk
of `f_* G` at `y` is the product of the stalks of `G` at the geometric points of `X` over `y`,
through `stalkRestrict`. -/
theorem bijective_stalkRestrict {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y) :
    Function.Bijective
      (fun (v : ToType ((pointSmallEtale y).sheafFiber.obj
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G))) (t : f.GeometricFiber y) ↦
        stalkRestrict f y t (ModuleCat.{u + 1} Λ) G v) := by
  let ι := algebraMap Ω (AlgebraicClosure Ω)
  let a : Spec (.of (AlgebraicClosure Ω)) ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom ι)
  let y' := a ≫ y
  let P := (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a (rfl : a ≫ y = y'))).app
    ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).obj G).obj
  have hP : Function.Bijective P := bijective_precompHom_apply Λ ι rfl _
  let lift : f.GeometricFiber y → f.GeometricFiber y' :=
    fun t ↦ ⟨a ≫ t.1, by rw [Category.assoc, t.2]⟩
  have hlift : Function.Bijective lift := bijective_specMap_comp_lift f ι y
  have key : ∀ v (t : f.GeometricFiber y),
      stalkRestrict f y' (lift t) _ G (P v) =
        (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom a (rfl : a ≫ t.1 = (lift t).1))).app G.obj
          (stalkRestrict f y t _ G v) :=
    fun v t ↦ stalkRestrict_precompHom_apply f Λ G y t a rfl (lift t) rfl v
  have hbar := bijective_stalkRestrict_of_isAlgClosed f Λ G y'
  refine ⟨fun v w hvw ↦ hP.1 (hbar.1 (funext fun t' ↦ ?_)), fun u ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hlift.2 t'
    have hvwt := congrFun hvw t
    simp only at hvwt
    exact (key v t).trans ((congrArg ((GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom a (rfl : a ≫ t.1 = (lift t).1))).app G.obj) hvwt).trans (key w t).symm)
  · choose s hs using hlift.2
    let u' : ∀ t' : f.GeometricFiber y', ToType ((pointSmallEtale t'.1).sheafFiber.obj G) :=
      fun t' ↦ (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom a (congrArg Subtype.val (hs t')))).app G.obj (u (s t'))
    obtain ⟨v', hv'⟩ := hbar.2 u'
    obtain ⟨v, rfl⟩ := hP.2 v'
    refine ⟨v, funext fun t ↦ (bijective_precompHom_apply Λ ι
      (rfl : a ≫ t.1 = (lift t).1) G.obj).1 ?_⟩
    have h1 := (key v t).symm.trans (congrFun hv' (lift t))
    refine h1.trans ?_
    have h2 : ∀ (x : f.GeometricFiber y) (_ : x = t) (h : a ≫ x.1 = (lift t).1),
        (GrothendieckTopology.Point.Hom.presheafFiber (precompHom a h)).app G.obj (u x) =
          (GrothendieckTopology.Point.Hom.presheafFiber
            (precompHom a (rfl : a ≫ t.1 = (lift t).1))).app G.obj (u t) := by
      rintro x rfl h
      rfl
    exact h2 (s (lift t)) (hlift.1 (hs (lift t))) _

end Decomposition

end Langlands.Geometry.SeparableFiniteEtaleStalk

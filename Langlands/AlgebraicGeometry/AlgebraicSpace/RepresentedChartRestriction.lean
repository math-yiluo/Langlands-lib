import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange
import Langlands.AlgebraicGeometry.Descent.LocallyQuasiFiniteDescent.FlatImage
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange

/-! # Scheme maps of restricted charts with represented target -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

variable {S T : Scheme.{u}} (t : T ⟶ S) {F : Presheaf S}
variable {Q : Over T} (r : ((restrictPresheaf t).obj F).RepresentableBy Q)

/-- The scheme map corresponding to a chart after restriction to a base where its target
is represented. -/
def restrictedChartHom {U : Over S} (a : (schemeYoneda S).obj U ⟶ F) :
    (Over.pullback t).obj U ⟶ Q :=
  (schemeYoneda T).preimage
    (restrictAtlas t a ≫ (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _ r).inv)

theorem map_restrictedChartHom {U : Over S} (a : (schemeYoneda S).obj U ⟶ F) :
    (schemeYoneda T).map (restrictedChartHom t r a) ≫
        (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _ r).hom =
      restrictAtlas t a := by
  simp [restrictedChartHom]

/-- After applying the representing equivalence, evaluation of the restricted chart is
evaluation of the original chart on the adjoint point. -/
theorem homEquiv_comp_restrictedChartHom {U : Over S} (a : (schemeYoneda S).obj U ⟶ F)
    {V : Over T} (x : V ⟶ (Over.pullback t).obj U) :
    r.homEquiv (x ≫ restrictedChartHom t r a) =
      a.app (op ((Over.map t).obj V)) ⟨((Over.mapPullbackAdj t).homEquiv V U).symm x⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (map_restrictedChartHom t r a) (op V))
    ⟨x⟩

@[reassoc]
theorem restrictedChartHom_naturality {U U' : Over S} (a : (schemeYoneda S).obj U ⟶ F)
    (i : U' ⟶ U) :
    (Over.pullback t).map i ≫ restrictedChartHom t r a =
      restrictedChartHom t r ((schemeYoneda S).map i ≫ a) := by
  apply r.homEquiv.injective
  rw [homEquiv_comp_restrictedChartHom, ← Category.id_comp (restrictedChartHom t r
    ((schemeYoneda S).map i ≫ a)), homEquiv_comp_restrictedChartHom]
  change a.app _ ⟨((Over.mapPullbackAdj t).homEquiv _ _).symm ((Over.pullback t).map i)⟩ =
    a.app _ ⟨((Over.mapPullbackAdj t).homEquiv _ _).symm (𝟙 _) ≫ i⟩
  rw [← Adjunction.homEquiv_naturality_right_symm, Category.id_comp]

/-- Étaleness of a restricted chart is étaleness of the represented scheme morphism. -/
theorem etale_restrictedChartHom {U : Over S} {a : (schemeYoneda S).obj U ⟶ F}
    (ha : IsEtale a) : Etale (restrictedChartHom t r a).left := by
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let := MorphismProperty.RespectsIso.inverseImage (@Etale.{u}) (Over.forget T)
  have h : IsEtale (restrictAtlas t a) := relative_restrictAtlas (@Etale.{u}) ha
  rw [← map_restrictedChartHom t r a] at h
  apply MorphismProperty.of_relative_map (F := schemeYoneda T)
    (P := MorphismProperty.inverseImage (@Etale.{u}) (Over.forget T))
  exact (MorphismProperty.cancel_right_of_respectsIso ((MorphismProperty.inverseImage
    (@Etale.{u}) (Over.forget T)).relative (schemeYoneda T)) _ _).mp h

/-- The chart over the original base defined by the universal point of the represented
restriction. -/
def restrictedTargetChart :
    (schemeYoneda S).obj ((Over.map t).obj Q) ⟶ F :=
  uliftYonedaEquiv.symm (r.homEquiv (𝟙 Q))

theorem restrictedTargetChart_app {V : Over T} (v : V ⟶ Q) :
    (restrictedTargetChart t r).app (op ((Over.map t).obj V)) ⟨(Over.map t).map v⟩ =
      r.homEquiv v := by
  rw [restrictedTargetChart, uliftYonedaEquiv_symm_apply_app, ← Category.comp_id v,
    r.homEquiv_comp]
  rfl

/-- Pulling a chart back along the universal point of a represented restriction is
the restricted chart on the underlying schemes. -/
theorem isPullback_restrictedChartHom {U : Over S} (a : (schemeYoneda S).obj U ⟶ F) :
    IsPullback ((schemeYoneda S).map ((Over.mapPullbackAdj t).counit.app U))
      ((schemeYoneda S).map ((Over.map t).map (restrictedChartHom t r a)))
      a (restrictedTargetChart t r) := by
  let Y := schemeYoneda S
  let P := (Over.pullback t).obj U
  let b := (Over.mapPullbackAdj t).counit.app U
  let f := restrictedChartHom t r a
  let p := (Over.map t).map f
  let h := restrictedTargetChart t r
  have hw : Y.map b ≫ a = Y.map p ≫ h := by
    apply uliftYonedaEquiv.injective
    change a.app _ ⟨(𝟙 ((Over.map t).obj P)) ≫ b⟩ =
      h.app _ ⟨(𝟙 ((Over.map t).obj P)) ≫ (Over.map t).map f⟩
    rw [Category.id_comp, Category.id_comp, restrictedTargetChart_app,
      ← Category.id_comp f, homEquiv_comp_restrictedChartHom, Adjunction.homEquiv_counit,
      (Over.map t).map_id, Category.id_comp]
  refine IsPullback.of_forall_isPullback_app fun W => ?_
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app hw W, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ ⟨hb, hp⟩
    apply ULift.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun q : W.unop ⟶ U => q.left) (congrArg ULift.down hb)
    · have hq : x ≫ p = y ≫ p := congrArg ULift.down hp
      have hq' := congrArg (fun q : W.unop ⟶ (Over.map t).obj Q => q.left ≫ Q.hom) hq
      simp only [Over.comp_left, Category.assoc] at hq'
      change x.left ≫ f.left ≫ Q.hom = y.left ≫ f.left ≫ Q.hom at hq'
      rwa [Over.w f] at hq'
  · rintro ⟨x⟩ ⟨y⟩ hxy
    let V : Over T := Over.mk (y.left ≫ Q.hom)
    let y' : V ⟶ Q := Over.homMk y.left rfl
    let e : (Over.map t).obj V ≅ W.unop := Over.isoMk (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.id_comp, Over.map_obj_hom, V, Over.mk_hom,
        Category.assoc]
      exact (Over.w y).symm)
    have hy : e.hom ≫ y = (Over.map t).map y' :=
      Over.OverMorphism.ext (by change 𝟙 _ ≫ y.left = y.left; simp only [Category.id_comp])
    let z := (Over.mapPullbackAdj t).homEquiv V U (e.hom ≫ x)
    have hz : (Over.map t).map z ≫ b = e.hom ≫ x := by
      exact ((Over.mapPullbackAdj t).homEquiv_counit V U z).symm.trans
        (Equiv.symm_apply_apply _ _)
    have hz' : z ≫ f = y' := by
      apply r.homEquiv.injective
      rw [homEquiv_comp_restrictedChartHom, Equiv.symm_apply_apply,
        ← restrictedTargetChart_app t r y', ← hy]
      exact (a.naturality_apply e.hom.op ⟨x⟩).trans
        ((congrArg (F.map e.hom.op) hxy).trans (h.naturality_apply e.hom.op ⟨y⟩).symm)
    refine ⟨ULift.up (e.inv ≫ (Over.map t).map z), ULift.ext ?_, ULift.ext ?_⟩
    · change (e.inv ≫ (Over.map t).map z) ≫ b = x
      rw [Category.assoc, hz, e.inv_hom_id_assoc]
    · change (e.inv ≫ (Over.map t).map z) ≫ (Over.map t).map f = y
      rw [Category.assoc, ← (Over.map t).map_comp, hz', ← hy, e.inv_hom_id_assoc]

/-- In a represented restriction, membership in the sheafified image of a flat chart
locally of finite presentation is containment of the point map in the scheme image. -/
theorem mem_sheafifiedChartImage_iff {U : Over S} (a : (schemeYoneda S).obj U ⟶ F)
    (ha : (LocallyQuasiFiniteDescent.flatLFP S).relative (schemeYoneda S) a)
    {V : Over T} (v : V ⟶ Q) :
    r.homEquiv v ∈ ((Subfunctor.range a).sheafify (fppfTopology S)).obj
      (op ((Over.map t).obj V)) ↔
      Set.range v.left ⊆ Set.range (restrictedChartHom t r a).left := by
  let g := restrictedTargetChart t r
  let p := (Over.map t).map (restrictedChartHom t r a)
  let w := (Over.map t).map v
  have sq := isPullback_restrictedChartHom t r a
  have hp := ha.2 g _ p sq
  have : Flat p.left := hp.1
  have : LocallyOfFinitePresentation p.left := hp.2
  rw [← restrictedTargetChart_app t r v]
  change ULift.up w ∈ (((Subfunctor.range a).sheafify (fppfTopology S)).preimage g).obj
    (op ((Over.map t).obj V)) ↔ Set.range w.left ⊆ Set.range p.left
  rw [← LocallyQuasiFiniteDescent.preimage_sheafify_range_eq g p sq,
    ← LocallyQuasiFiniteDescent.range_flatImageι p,
    ← OpenSubfunctorLifting.factors_through_open_iff (LocallyQuasiFiniteDescent.flatImageι p) w]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.down, congrArg ULift.down hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

section Group

variable {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}
variable (rg : ((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q)

/-- A scheme representing the restriction of a group presheaf carries the associated
group scheme structure. -/
abbrev representedGroup : Langlands.GroupScheme T :=
  let := GrpObj.ofRepresentableBy Q ((Over.map t).op ⋙ G) rg
  { X := Q }

/-- The representing equivalence respects the group laws on all points. -/
def representedGroupHom (V : Over T) :
    letI := (representedGroup t rg).grp
    (V ⟶ Q) →* G.obj (op ((Over.map t).obj V)) := by
  letI : GrpObj Q := (representedGroup t rg).grp
  let value {W : Over T} (x : W ⟶ Q) : G.obj (op ((Over.map t).obj W)) := rg.homEquiv x
  have comp_value {W W' : Over T} (f : W ⟶ W') (x : W' ⟶ Q) :
      value (f ≫ x) = G.map ((Over.map t).map f).op (value x) := rg.homEquiv_comp f x
  refine MonoidHom.mk' (fun x => value x) fun a b => ?_
  let z := value (fst Q Q) * value (snd Q Q)
  change value (lift a b ≫ rg.homEquiv.symm z) = value a * value b
  rw [comp_value, show value (rg.homEquiv.symm z) = z from Equiv.apply_symm_apply _ _]
  dsimp only [z]
  rw [map_mul, ← comp_value, ← comp_value, lift_fst, lift_snd]

@[simp]
theorem representedGroupHom_apply (V : Over T) (x : V ⟶ (representedGroup t rg).X) :
    representedGroupHom t rg V x = rg.homEquiv x :=
  rfl

theorem representedGroup_homEquiv_symm_one (V : Over T) :
    letI := (representedGroup t rg).grp
    rg.homEquiv.symm (1 : G.obj (op ((Over.map t).obj V))) = (1 : V ⟶ Q) := by
  let : GrpObj Q := (representedGroup t rg).grp
  apply rg.homEquiv.injective
  rw [Equiv.apply_symm_apply, ← representedGroupHom_apply,
    map_one]

end Group

end Langlands.AlgebraicGeometry.AlgebraicSpace

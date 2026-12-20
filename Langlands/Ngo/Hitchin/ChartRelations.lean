import Langlands.Ngo.Hitchin.FamilyComponents

/-! # Connected families via rational points on a smooth atlas -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry (componentOpen componentMap)
open Langlands.AlgebraicGeometry.ComponentConstant
open Langlands.GroupScheme.IdentityComponent (basePoint)

namespace Langlands.Ngo.Hitchin.FamilyAtlas

variable {k : Type u} [Field k] [IsAlgClosed k]
  {F : Presheaf (Spec (CommRingCat.of k))} (A : FamilyAtlas F)

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A pair of chart points in the same component of the chart or giving the
same object in the presheaf. -/
def RationalStep (s t : pt ⟶ A.chart) : Prop :=
  sectionComponent A.chart s = sectionComponent A.chart t ∨ F.map s.op A.obj = F.map t.op A.obj

/-- Every rational object lifts to the atlas. -/
theorem rational_surjective : Function.Surjective (fun s : pt ⟶ A.chart => F.map s.op A.obj) := by
  intro η
  let R := A.cover η
  have : LocallyOfFiniteType R.scheme.hom := by
    rw [← Over.w R.test]
    change LocallyOfFiniteType (R.test.left ≫ 𝟙 _)
    rw [Category.comp_id]
    infer_instance
  obtain ⟨x, _⟩ := R.test.left.surjective (basePoint k)
  let t := representative R.scheme (.mk x)
  have ht : t ≫ R.test = 𝟙 _ := Over.OverMorphism.ext (by
    change t.left ≫ R.test.left = 𝟙 _
    have h : R.test.left = R.scheme.hom := by
      simpa only [Category.comp_id] using (show R.test.left ≫ 𝟙 _ = _ from Over.w R.test)
    rw [h, Over.w]
    rfl)
  refine ⟨t ≫ R.chart, ?_⟩
  change F.map (t ≫ R.chart).op A.obj = η
  rw [op_comp, F.map_comp, types_comp_apply, R.eq, ← types_comp_apply, ← F.map_comp,
    ← op_comp, ht, op_id, F.map_id]
  rfl

variable [LocallyOfFiniteType A.chart.hom]
attribute [local instance] familyTopology

/-- A label respecting the two elementary relations agrees on any two
points in the same connected-family class. -/
theorem eq_of_familyClass_eq {D : Type v} (f : (pt ⟶ A.chart) → D)
    (hf : ∀ s t, A.RationalStep s t → f s = f t) (s t : pt ⟶ A.chart)
    (h : familyClass F (𝟙 _) (F.map s.op A.obj) = familyClass F (𝟙 _) (F.map t.op A.obj)) :
    f s = f t := by
  let d (x : A.chart.left) := f (representative A.chart (.mk x))
  have hd (x : A.chart.left) (u : pt ⟶ A.chart)
      (hu : sectionComponent A.chart u = .mk x) : d x = f u :=
    hf _ _ (.inl ((sectionComponent_representative _ _).trans hu.symm))
  have inv : A.Invariant d := by
    let R := A.cover A.obj
    have : LocallyOfFiniteType R.scheme.hom := by
      rw [← Over.w R.test]
      infer_instance
    intro w
    let a := representative R.scheme (.mk w)
    have he (q : R.scheme ⟶ A.chart) : d (q.left w) = f (a ≫ q) :=
      hd _ _ (congrArg (componentMap q.left) (sectionComponent_representative R.scheme (.mk w)))
    rw [he R.chart, he R.test]
    apply hf
    right
    rw [op_comp, op_comp, F.map_comp, F.map_comp, types_comp_apply, types_comp_apply, R.eq]
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  have hc : Continuous d := by
    let : IsLocallyNoetherian A.chart.left := LocallyOfFiniteType.isLocallyNoetherian A.chart.hom
    let : DiscreteTopology (_root_.ConnectedComponents A.chart.left) :=
      discreteTopology_iff_isOpen_singleton.mpr fun c => by
        rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
        exact (componentOpen A.chart.left c).isOpen
    exact (continuous_of_discreteTopology (f := f ∘ representative A.chart)).comp
      ConnectedComponents.continuous_coe
  let g := (A.continuous_descend inv hc).connectedComponentsLift
  have hg (a : pt ⟶ A.chart) :
      g (toPointComponents F (𝟙 _) (familyClass F (𝟙 _) (F.map a.op A.obj))) = f a := by
    change A.descend inv (familyPoint (F.map a.op A.obj) (basePoint k)) = f a
    rw [familyPoint_map, A.descend_chart]
    exact hd _ _ rfl
  exact (hg s).symm.trans ((congrArg (g ∘ toPointComponents F (𝟙 _)) h).trans (hg t))

/-- The two relations on the chart generate the entire relation from
arbitrary connected families. -/
theorem familyClass_eq_iff (s t : pt ⟶ A.chart) :
    familyClass F (𝟙 _) (F.map s.op A.obj) = familyClass F (𝟙 _) (F.map t.op A.obj) ↔
      Relation.EqvGen A.RationalStep s t := by
  constructor
  · intro h
    exact Quot.eqvGen_exact (A.eq_of_familyClass_eq (Quot.mk A.RationalStep)
      (fun _ _ e => Quot.sound e) s t h)
  · intro h
    induction h with
    | rel a b e =>
      rcases e with he | he
      · exact familyClass_eq_of_component a b A.obj he
      · rw [he]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

end Langlands.Ngo.Hitchin.FamilyAtlas

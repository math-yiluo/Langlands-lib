import Langlands.Ngo.Hitchin.FamilyPoints
import Langlands.AlgebraicGeometry.ComponentConstantRationalMaps
import Langlands.AlgebraicGeometry.AlgClosedConnectedProof

/-! # Connected families and components of the point space -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry (componentOpen componentScheme componentι componentMap
  componentMap_mk mem_componentOpen algClosedConnected)
open Langlands.AlgebraicGeometry.ComponentConstant (representative sectionComponent
  sectionComponent_representative)

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω]
  (F : Presheaf B) (b : Spec (CommRingCat.of Ω) ⟶ B)

/-- A pair of specializations at rational sections of one connected scheme over `Ω`. -/
inductive FamilyStep : F.obj (op (Over.mk b)) → F.obj (op (Over.mk b)) → Prop
  | pair {S : Over B} [ConnectedSpace S.left] (π : S ⟶ Over.mk b)
      (s t : Over.mk b ⟶ S) (hs : s ≫ π = 𝟙 _) (ht : t ≫ π = 𝟙 _)
      (η : F.obj (op S)) : FamilyStep (F.map s.op η) (F.map t.op η)

/-- Classes of `Ω`-valued sections under chains of connected `Ω`-families. -/
def familyComponents := Quot (FamilyStep F b)

def familyClass : F.obj (op (Over.mk b)) → familyComponents F b := Quot.mk _

/-- The connected components for the final topology of all scheme families. -/
def pointComponents := @ConnectedComponents (Points F) (familyTopology F)

attribute [local instance] familyTopology

/-- The map to topological components, independent of the choice of chart. -/
def toPointComponents : familyComponents F b → pointComponents F :=
  Quot.lift (fun η => ConnectedComponents.mk (familyPoint (F := F) η (closedPoint Ω))) (by
    intro η η' h
    cases h with
    | pair π s t _ _ ξ =>
      let x : (Over.mk b).left := closedPoint Ω
      change ConnectedComponents.mk (familyPoint (F.map s.op ξ) x) =
        ConnectedComponents.mk (familyPoint (F.map t.op ξ) x)
      rw [familyPoint_map, familyPoint_map]
      exact congrArg (continuous_familyPoint ξ).connectedComponentsMap
        (Subsingleton.elim (ConnectedComponents.mk (s.left x)) (ConnectedComponents.mk (t.left x))))

lemma toPointComponents_class (η : F.obj (op (Over.mk b))) :
    toPointComponents F b (familyClass F b η) =
      ConnectedComponents.mk (familyPoint (F := F) η (closedPoint Ω)) := rfl

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k]
  {F : Presheaf (Spec (CommRingCat.of k))} {b : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k)}
  {U : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
private theorem map_comp_value {S T V : Over (Spec (CommRingCat.of k))}
    (a : S ⟶ T) (f : T ⟶ V) (η : F.obj (op V)) :
    F.map (a ≫ f).op η = F.map a.op (F.map f.op η) := by
  rw [op_comp, F.map_comp]
  rfl

omit [IsAlgClosed k] in
private theorem lift_to_component [IsLocallyNoetherian U.left]
    (s : Over.mk b ⟶ U) (c : _root_.ConnectedComponents U.left)
    (hs : ConnectedComponents.mk (s.left (closedPoint Ω)) = c) :
    ∃ i : Spec (CommRingCat.of Ω) ⟶ componentScheme U.left c,
      i ≫ componentι U.left c = s.left := by
  have h : Set.range s.left ⊆ Set.range (componentι U.left c) := by
    rw [componentι, Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have : x = closedPoint Ω := @Subsingleton.elim (Spec (CommRingCat.of Ω)) _ _ _
    exact (mem_componentOpen c _).mpr (this.symm ▸ hs)
  exact ⟨IsOpenImmersion.lift _ _ h, IsOpenImmersion.lift_fac _ _ h⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem through_connected_scheme {C : Scheme.{u}} [ConnectedSpace C]
    (i : C ⟶ U.left) [LocallyOfFiniteType (i ≫ U.hom)] (s t : Over.mk b ⟶ U)
    (a d : Spec (CommRingCat.of Ω) ⟶ C) (ha : a ≫ i = s.left) (hd : d ≫ i = t.left)
    (ξ : F.obj (op U)) : familyClass F b (F.map s.op ξ) = familyClass F b (F.map t.op ξ) := by
  let f := i ≫ U.hom
  have : GeometricallyConnected f := algClosedConnected k C f
  let W := pullback f b
  have hc : ConnectedSpace W :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) b _ _ (.of_hasPullback _ _)
  let S : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.snd f b ≫ b)
  let π : S ⟶ Over.mk b := Over.homMk (pullback.snd f b) rfl
  let q : S ⟶ U := Over.homMk (pullback.fst f b ≫ i) (by
    rw [Category.assoc]
    exact pullback.condition)
  have lift (r : Over.mk b ⟶ U) (z : Spec (CommRingCat.of Ω) ⟶ C) (h : z ≫ i = r.left) :
      ∃ w : Over.mk b ⟶ S, w ≫ π = 𝟙 _ ∧ w ≫ q = r := by
    have hz : z ≫ f = 𝟙 _ ≫ b := by rw [Category.id_comp, show f = i ≫ U.hom from rfl,
      ← Category.assoc, h, Over.w]; rfl
    refine ⟨Over.homMk (pullback.lift z (𝟙 _) hz) (by
      change _ ≫ pullback.snd f b ≫ b = b
      rw [pullback.lift_snd_assoc]
      exact Category.id_comp b), ?_, ?_⟩
    · exact Over.OverMorphism.ext (pullback.lift_snd _ _ hz)
    · exact Over.OverMorphism.ext ((pullback.lift_fst_assoc z (𝟙 _) hz i).trans h)
  obtain ⟨s', hs, es⟩ := lift s a ha
  obtain ⟨t', ht, et⟩ := lift t d hd
  rw [← es, ← et, map_comp_value, map_comp_value]
  have : ConnectedSpace S.left := hc
  exact Quot.sound (.pair π s' t' hs ht (F.map q.op ξ))

/-- Two geometric points of a locally finite type test over an algebraically
closed base in the same component give the same connected-family class. -/
theorem familyClass_eq_of_component [LocallyOfFiniteType U.hom]
    (s t : Over.mk b ⟶ U) (ξ : F.obj (op U))
    (h : ConnectedComponents.mk (s.left (closedPoint Ω)) =
      ConnectedComponents.mk (t.left (closedPoint Ω))) :
    familyClass F b (F.map s.op ξ) = familyClass F b (F.map t.op ξ) := by
  let : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  let c := ConnectedComponents.mk (t.left (closedPoint Ω))
  obtain ⟨a, ha⟩ := lift_to_component s c h
  obtain ⟨d, hd⟩ := lift_to_component t c rfl
  exact through_connected_scheme (componentι U.left c) s t a d ha hd ξ

variable (b) (U) [LocallyOfFiniteType U.hom]

private def sample (c : _root_.ConnectedComponents U.left) : Over.mk b ⟶ U :=
  (Over.homMk b (by simp) : Over.mk b ⟶ Over.mk (𝟙 _)) ≫ representative U c

private lemma sample_component (c : _root_.ConnectedComponents U.left) :
    ConnectedComponents.mk ((sample b U c).left (closedPoint Ω)) = c := by
  change ConnectedComponents.mk ((representative U c).left (b (closedPoint Ω))) = c
  rw [@Subsingleton.elim (Spec (CommRingCat.of k)) _ (b (closedPoint Ω))
    (Langlands.GroupScheme.IdentityComponent.basePoint k)]
  exact sectionComponent_representative U c

namespace FamilyAtlas

variable (A : FamilyAtlas F) [LocallyOfFiniteType A.chart.hom]

private def label (x : A.chart.left) : familyComponents F b :=
  familyClass F b (F.map (sample b A.chart (.mk x)).op A.obj)

private lemma label_eq (x : A.chart.left) (s : Over.mk b ⟶ A.chart)
    (h : ConnectedComponents.mk (s.left (closedPoint Ω)) = ConnectedComponents.mk x) :
    A.label b x = familyClass F b (F.map s.op A.obj) :=
  familyClass_eq_of_component _ s A.obj ((sample_component b A.chart _).trans h.symm)

private lemma label_continuous [TopologicalSpace (familyComponents F b)] :
    Continuous (A.label b) := by
  let : IsLocallyNoetherian A.chart.left := LocallyOfFiniteType.isLocallyNoetherian A.chart.hom
  let : DiscreteTopology (_root_.ConnectedComponents A.chart.left) :=
    discreteTopology_iff_isOpen_singleton.mpr fun c => by
      rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
      exact (componentOpen A.chart.left c).isOpen
  let f := fun c => familyClass F b (F.map (sample b A.chart c).op A.obj)
  exact (continuous_of_discreteTopology (f := f)).comp ConnectedComponents.continuous_coe

private lemma label_invariant : A.Invariant (A.label b) := by
  let R := A.cover A.obj
  let : LocallyOfFiniteType R.scheme.hom := by
    rw [← Over.w R.test]
    infer_instance
  intro w
  let s := sample b R.scheme (.mk w)
  have h (q : R.scheme ⟶ A.chart) :
      A.label b (q.left w) = familyClass F b (F.map s.op (F.map q.op A.obj)) := by
    rw [← map_comp_value]
    exact A.label_eq b _ (s ≫ q) (congrArg (componentMap q.left) (sample_component b R.scheme _))
  rw [h R.chart, h R.test, R.eq]

variable [IsAlgClosed Ω]

omit [IsAlgClosed k] [LocallyOfFiniteType A.chart.hom] in
private lemma exists_lift (η : F.obj (op (Over.mk b))) :
    ∃ s : Over.mk b ⟶ A.chart, F.map s.op A.obj = η := by
  let R := A.cover η
  let V : Over (Spec (CommRingCat.of Ω)) := Over.mk R.test.left
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType R.test.left)
  obtain ⟨x, _⟩ := R.test.left.surjective (closedPoint Ω)
  let t := representative V (.mk x)
  have ht : t.left ≫ R.test.left = 𝟙 _ := Over.w t
  let s : Over.mk b ⟶ R.scheme := Over.homMk t.left (by
    rw [← Over.w R.test, ← Category.assoc, ht]
    exact Category.id_comp b)
  have hs : s ≫ R.test = 𝟙 _ := Over.OverMorphism.ext ht
  refine ⟨s ≫ R.chart, ?_⟩
  rw [map_comp_value, R.eq, ← map_comp_value, hs, op_id, F.map_id]
  rfl

/-- For a smooth atlas locally of finite type over an algebraically closed
field, connected families over any algebraically closed extension classify
the topological components of the point space. -/
def componentsEquiv : familyComponents F b ≃ pointComponents F := by
  let : TopologicalSpace (familyComponents F b) := ⊥
  let : DiscreteTopology (familyComponents F b) := ⟨rfl⟩
  have hd := A.label_invariant b
  have hc := A.continuous_descend hd (A.label_continuous b)
  refine ⟨toPointComponents F b, hc.connectedComponentsLift, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ η =>
      obtain ⟨s, rfl⟩ := A.exists_lift b η
      change A.descend hd (familyPoint (F.map s.op A.obj) (closedPoint Ω)) =
        familyClass F b (F.map s.op A.obj)
      rw [familyPoint_map s A.obj (closedPoint Ω), A.descend_chart]
      exact A.label_eq b _ s rfl
  · intro c
    obtain ⟨p, rfl⟩ := @ConnectedComponents.surjective_coe (Points F) _ c
    obtain ⟨x, rfl⟩ := A.surjective p
    change toPointComponents F b (A.descend hd (familyPoint A.obj x)) =
      ConnectedComponents.mk (familyPoint A.obj x)
    rw [A.descend_chart, label, toPointComponents_class,
      familyPoint_map (sample b A.chart (.mk x)) A.obj (closedPoint Ω)]
    exact congrArg (continuous_familyPoint A.obj).connectedComponentsMap
      (sample_component b A.chart (.mk x))

@[simp] theorem componentsEquiv_apply (c : familyComponents F b) :
    A.componentsEquiv b c = toPointComponents F b c := rfl

variable {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
  (b' : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of k))

/-- Identify connected-family classes over two algebraically closed extensions
using the same point space over the ground field. -/
def changeField : familyComponents F b ≃ familyComponents F b' :=
  (A.componentsEquiv b).trans (A.componentsEquiv b').symm

theorem changeField_class (i : Over.mk b' ⟶ Over.mk b) (η : F.obj (op (Over.mk b))) :
    A.changeField b b' (familyClass F b η) = familyClass F b' (F.map i.op η) := by
  apply (A.componentsEquiv b').injective
  rw [changeField, Equiv.trans_apply, Equiv.apply_symm_apply, componentsEquiv_apply,
    componentsEquiv_apply, toPointComponents_class, toPointComponents_class,
    familyPoint_map i η (closedPoint Ω')]
  exact congrArg (fun x => ConnectedComponents.mk (familyPoint η x))
    (@Subsingleton.elim (Spec (CommRingCat.of Ω)) _ _ _)

end FamilyAtlas

end Geometric
end Langlands.Ngo.Hitchin

import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceFiniteProductSections
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-! # Evaluating an fppf stack on a disjoint union of schemes -/

noncomputable section
universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.Stacks.Coproduct

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w})
  [F.IsStack (Scheme.fppfTopology.over S)]

/-- The empty covering family determines a unique arrow on an empty test. -/
@[instance_reducible] def emptyHom {W : Over S} [IsEmpty W.left] (M N : F.obj (.mk (op W))) :
    Unique (M ⟶ N) := by
  let e : ∀ _ : Empty, W ⟶ W := fun _ => 𝟙 _
  have he : Sieve.ofArrows _ e ∈ Scheme.fppfTopology.over S W := by
    rw [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot,
      GrothendieckTopology.mem_over_iff, (Sieve.overEquiv W).map_bot]
    exact (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage) _ W.left.bot_mem_grothendieckTopology
  let h := F.fullyFaithfulToDescentData e he
  let a : (F.toDescentData e).obj M ⟶ (F.toDescentData e).obj N :=
    ⟨fun i => i.elim, by intros _ _ i; exact i.elim⟩
  refine ⟨⟨h.preimage a⟩, fun b => ?_⟩
  apply h.map_injective
  exact Pseudofunctor.DescentData.hom_ext (fun i => i.elim)

lemma empty_ext {W : Over S} [IsEmpty W.left] {M N : F.obj (.mk (op W))} (a b : M ⟶ N) : a = b :=
  ((emptyHom F M N).uniq a).trans ((emptyHom F M N).uniq b).symm

variable {ι : Type u} {V : ι → Over S} {T : Over S} (j : ∀ i, V i ⟶ T)
  (hc : IsColimit (Cofan.mk T.left (fun i => (j i).left)))
  {W : Over S} {i k : ι}

include hc in
lemma same_index [Nonempty W.left] (a : W ⟶ V i) (b : W ⟶ V k)
    (hab : a ≫ j i = b ≫ j k) : i = k := by
  by_contra hik
  have hinit : IsInitial W.left :=
    .ofCoproductDisjointOfCommSq hik hc a.left b.left (congrArg CommaMorphism.left hab)
  have : IsEmpty W.left := isInitial_iff_isEmpty.mp ⟨hinit⟩
  exact isEmptyElim (Classical.arbitrary W.left)

include hc in
lemma same_arrow (a b : W ⟶ V i) (hab : a ≫ j i = b ≫ j i) : a = b := by
  have hm : Mono ((Over.forget S).map (j i)) := Mono.of_coproductDisjoint hc i
  have : Mono (j i) := (Over.forget S).mono_of_mono_map hm
  exact (cancel_mono (j i)).mp hab

variable (M : ∀ i, F.obj (.mk (op (V i))))

/-- A transition is forced by the empty cover or by equality of the two legs. -/
def transition (a : W ⟶ V i) (b : W ⟶ V k) (hab : a ≫ j i = b ≫ j k) :
    (F.map a.op.toLoc).toFunctor.obj (M i) ⟶ (F.map b.op.toLoc).toFunctor.obj (M k) := by
  classical
  by_cases h : IsEmpty W.left
  · exact (emptyHom F _ _).default
  · have := not_isEmpty_iff.mp h
    exact eqToHom (by
      have e := same_index j hc a b hab
      subst k
      rw [same_arrow j hc a b hab])

include hc in
lemma transition_self (a : W ⟶ V i) : transition F j hc M a a rfl = 𝟙 _ := by
  classical
  by_cases h : IsEmpty W.left
  · exact empty_ext F _ _
  · simp [transition, h]

/-- Every family is a descent datum for a disjoint union. -/
def datum : F.DescentData j where
  obj := M
  hom _ _ _ _ a b ha hb := transition F j hc M a b (ha.trans hb.symm)
  hom_self _ _ _ a _ := transition_self F j hc M a
  pullHom_hom := by
    intro Y W g q q' hq i k a b ha hb ga gb hga hgb
    by_cases h : IsEmpty Y.left
    · exact empty_ext F _ _
    · have := not_isEmpty_iff.mp h
      have e := same_index j hc ga gb (by rw [← hga, ← hgb, Category.assoc,
        Category.assoc, ha, hb])
      subst k
      have e := same_arrow j hc a b (ha.trans hb.symm)
      subst b
      subst gb
      subst ga
      rw [transition_self, transition_self]
      simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ← Cat.Hom₂.comp_app]
  hom_comp := by
    intro W q i k l a b c ha hb hcc
    by_cases h : IsEmpty W.left
    · exact empty_ext F _ _
    · have := not_isEmpty_iff.mp h
      have e := same_index j hc a b (ha.trans hb.symm)
      have e' := same_index j hc a c (ha.trans hcc.symm)
      subst k
      subst l
      have d := same_arrow j hc a b (ha.trans hb.symm)
      have d' := same_arrow j hc a c (ha.trans hcc.symm)
      subst b
      subst c
      simp [transition_self]

/-- Forget the transitions, retaining all components and their arrows. -/
def components : F.DescentData j ⥤ (∀ i, F.obj (.mk (op (V i)))) where
  obj D := D.obj
  map a := a.hom

include hc in
theorem components_isEquivalence : (components F j).IsEquivalence := by
  have : (components F j).Faithful :=
    ⟨fun h => Pseudofunctor.DescentData.hom_ext (congrFun h)⟩
  have : (components F j).Full := by
    constructor
    intro D E a
    refine ⟨⟨a, ?_⟩, rfl⟩
    intro W q i k b c hb hcc
    by_cases h : IsEmpty W.left
    · exact empty_ext F _ _
    · have := not_isEmpty_iff.mp h
      have e := same_index j hc b c (hb.trans hcc.symm)
      subst k
      have d := same_arrow j hc b c (hb.trans hcc.symm)
      subst c
      rw [D.hom_self q b hb, E.hom_self q b hb, Category.id_comp, Category.comp_id]
  have : (components F j).EssSurj :=
    ⟨fun N => ⟨datum F j hc N, ⟨Iso.refl N⟩⟩⟩
  exact {}

/-- Restriction to the component schemes, acting componentwise on arrows. -/
def restrict : F.obj (.mk (op T)) ⥤ (∀ i, F.obj (.mk (op (V i)))) :=
  F.toDescentData j ⋙ components F j

include hc in
theorem restrict_isEquivalence : (restrict F j).IsEquivalence := by
  have := F.isEquivalence_toDescentData j (AlgebraicSpace.FppfCoproduct.covering V T j hc)
  have := components_isEquivalence F j hc
  unfold restrict
  infer_instance

end Langlands.AlgebraicGeometry.Stacks.Coproduct

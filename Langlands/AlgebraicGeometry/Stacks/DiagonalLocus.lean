import Langlands.AlgebraicGeometry.Stacks.PointRefinement
import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperCoverFPComposite

/-! # The closed locus of geometric isomorphism -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open Langlands.CategoryTheory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks.PointGeometry

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U V T : Over S}

section Space

open AlgebraicSpace

private def projection (X : AlgebraicSpace S) : AlgebraicSpace.Points X.presheaf → S :=
  schemePointsTo (Over.mk (𝟙 S)) ∘ AlgebraicSpace.Points.map (hom (structuralMorphism X))

private lemma projection_chart {X : AlgebraicSpace S}
    (a : (schemeYoneda S).obj U ⟶ X.presheaf) (x : U.left) :
    projection X (chartPointMap a x) = U.hom x := by
  let f : U ⟶ Over.mk (𝟙 S) := Over.homMk U.hom
  have hw : a ≫ hom (structuralMorphism X) = (schemeYoneda S).map f :=
    (basePresheafIsTerminal S).hom_ext _ _
  unfold projection chartPointMap
  dsimp only [Function.comp_apply]
  rw [← AlgebraicSpace.Points.map_comp, hw, schemePointsTo_map, schemePointsTo_schemePoint]
  rfl

private lemma proper_chart (X : AlgebraicSpace S) (h : IsProperMorphism (structuralMorphism X)) :
    ∃ (U : Over S) (_a : (schemeYoneda S).obj U ⟶ X.presheaf),
      LocallyOfFiniteType U.hom ∧ IsClosed (Set.range U.hom) ∧
      ∀ (Z : Over S), X.presheaf.obj (op Z) → Set.range Z.hom ⊆ Set.range U.hom := by
  obtain ⟨U, V, a, b, f, _, hs, hb, hf, _⟩ := h.2.2.1
  change (schemeYoneda S).obj V ⟶ (schemeYoneda S).obj (Over.mk (𝟙 S)) at b
  obtain ⟨g, rfl⟩ := (schemeYoneda S).map_surjective b
  have hg : Etale g.left := MorphismProperty.of_relative_map
    (P := MorphismProperty.inverseImage (@Etale.{u}) (Over.forget S)) hb
  have hv : Etale V.hom := by
    have e : g.left ≫ 𝟙 S = V.hom := Over.w g
    have e' : g.left = V.hom := (Category.comp_id g.left).symm.trans e
    exact e' ▸ hg
  have hr : Set.range U.hom = Set.range (projection X) := by
    have eq : (U.hom : U.left → S) = projection X ∘ chartPointMap a :=
      funext fun x => (projection_chart a x).symm
    rw [eq, Set.range_comp, (surjective_chartPointMap a hs).range_eq, Set.image_univ]
  refine ⟨U, a, ?_, ?_, ?_⟩
  · rw [← Over.w f]
    infer_instance
  · rw [hr]
    let := pointTopology X.presheaf
    let := pointTopology ((schemeYoneda S).obj (Over.mk (𝟙 S)))
    exact ((schemePointsHomeomorph (Over.mk (𝟙 S))).isClosedMap.comp
      h.2.2.2.isClosedMap_points).isClosed_range
  · rintro Z z _ ⟨x, rfl⟩
    rw [hr]
    exact ⟨_, projection_chart (uliftYonedaEquiv.{u + 1}.symm z) x⟩

end Space

/-- A lift of the point along which the two families are isomorphic. -/
def locus (ξ η : Obj F U) : Set U.left :=
  {x | ∃ (W : Over S) (a : W ⟶ U) (w : W.left), a.left w = x ∧
    Nonempty (pull a ξ ≅ pull a η)}

/-- The test over the original base associated to a test over `U.left`. -/
abbrev down (U : Over S) (Z : Over U.left) : (Over.map U.hom).obj Z ⟶ U :=
  (U.iteratedSliceBackward.obj Z).hom

def adjust (a : V ⟶ U) : (Over.map U.hom).obj (Over.mk a.left) ⟶ V :=
  Over.homMk (𝟙 _) (by simp)

lemma adjust_comp (a : V ⟶ U) : adjust a ≫ a = down U (Over.mk a.left) := by
  ext
  exact Category.id_comp _

lemma locus_chart [∀ A, IsGroupoid (Obj F A)] (h : IsSeparatedStack F) (ξ η : Obj F U) :
    ∃ (W : Over S) (a : W ⟶ U), LocallyOfFiniteType a.left ∧
      Nonempty (pull a ξ ≅ pull a η) ∧ IsClosed (locus ξ η) ∧ locus ξ η = Set.range a.left := by
  obtain ⟨X, ⟨e⟩, hX⟩ := h U ξ η
  obtain ⟨Z, a, hf, hc, hr⟩ := proper_chart X hX
  let m : pull (down U Z) ξ ⟶ pull (down U Z) η := uliftYonedaEquiv.{u + 1} (a ≫ e.hom)
  let i := asIso m
  have eq : locus ξ η = Set.range Z.hom := by
    ext x
    constructor
    · rintro ⟨V, p, v, rfl, ⟨j⟩⟩
      let d := down U (Over.mk p.left)
      let j' := PseudofunctorPointFiber.pullIso j (adjust p) d d (adjust_comp p) (adjust_comp p)
      exact hr (Over.mk p.left) (e.inv.app _ j'.hom) ⟨v, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, down U Z, z, rfl, ⟨i⟩⟩
  exact ⟨_, down U Z, hf, ⟨i⟩, eq.symm ▸ hc, eq⟩

lemma locus_closed [∀ A, IsGroupoid (Obj F A)] (h : IsSeparatedStack F) (ξ η : Obj F U) :
    IsClosed (locus ξ η) := by
  obtain ⟨_, _, _, _, hc, _⟩ := locus_chart h ξ η
  exact hc

end Langlands.AlgebraicGeometry.Stacks.PointGeometry

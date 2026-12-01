import Langlands.GroupScheme.KernelPair
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Homomorphisms with local sections and smooth kernel are smooth -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {S : Scheme.{u}} {G Q : GroupScheme S}

/-- A homomorphism `q : G ⟶ Q` with a section `s` over an open `U` of `Q` restricts over `U`
to a base change, along `s`, of the projection `G × ker q ⟶ G`. -/
theorem exists_isPullback_morphismRestrict_of_section (q : G ⟶ Q) (U : Q.X.left.Opens)
    (s : U.toScheme ⟶ G.X.left) (hs : s ≫ q.hom.hom.left = U.ι) :
    ∃ l : (q.hom.hom.left ⁻¹ᵁ U).toScheme ⟶ (G.X ⊗ (kernel q).X).left,
      IsPullback l (q.hom.hom.left ∣_ U) (fst G.X (kernel q).X).left s := by
  have big : IsPullback (q.hom.hom.left ⁻¹ᵁ U).ι (q.hom.hom.left ∣_ U) q.hom.hom.left
      (s ≫ q.hom.hom.left) := by
    rw [hs]
    exact (isPullback_morphismRestrict q.hom.hom.left U).flip
  exact ⟨_, IsPullback.of_right' big (KernelPair.isPullback_scheme q).flip⟩

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of group schemes with smooth kernel which has a section over a neighbourhood
of every point of the target is smooth. -/
theorem smooth_of_local_sections (q : G ⟶ Q) [Smooth (kernel q).X.hom]
    (h : ∀ a : Q.X.left, ∃ (U : Q.X.left.Opens) (s : U.toScheme ⟶ G.X.left),
      a ∈ U ∧ s ≫ q.hom.hom.left = U.ι) : Smooth q.hom.hom.left := by
  choose U s hU hs using h
  have hp : Smooth (fst G.X (kernel q).X).left := by
    change Smooth (pullback.fst G.X.hom (kernel q).X.hom)
    infer_instance
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth.{u}) U
    (top_le_iff.1 fun a _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨a, hU a⟩) fun a ↦ ?_
  obtain ⟨l, hl⟩ := exists_isPullback_morphismRestrict_of_section q (U a) (s a) (hs a)
  exact MorphismProperty.of_isPullback hl hp

/-- A morphism which has a section over a neighbourhood of every point of the target is
surjective. -/
theorem surjective_of_local_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ a : Y, ∃ (U : Y.Opens) (s : U.toScheme ⟶ X), a ∈ U ∧ s ≫ f = U.ι) :
    Surjective f := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨U, s, ha, hs⟩ := h a
  refine ⟨s ⟨a, ha⟩, ?_⟩
  exact (Scheme.Hom.comp_apply s f _).symm.trans
    (congrArg (fun g : U.toScheme ⟶ Y ↦ g ⟨a, ha⟩) hs)

end Langlands.GroupScheme

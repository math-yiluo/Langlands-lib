import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionRepresentability

/-! # The affine-chart Weil restriction along the identity extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false

section SelfPullback

variable {S : Scheme.{u}} (s : S ⟶ S) (hs : s = 𝟙 S)

/-- For an endomorphism `s` equal to the identity, the canonical morphism from a scheme over
`S` to its pullback along `s`, with first projection the identity. -/
def selfPullbackLift (T : Over S) : T ⟶ (Over.pullback s).obj T :=
  Over.homMk (pullback.lift (𝟙 T.left) T.hom (by rw [hs, Category.id_comp, Category.comp_id]))
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem selfPullbackLift_left_fst (T : Over S) :
    (selfPullbackLift s hs T).left ≫ pullback.fst T.hom s = 𝟙 T.left :=
  pullback.lift_fst _ _ _

/-- The canonical lift into the pullback along an endomorphism equal to the identity is an
isomorphism. -/
instance selfPullbackLift_isIso (T : Over S) : IsIso (selfPullbackLift s hs T) := by
  subst hs
  have : IsIso (selfPullbackLift (𝟙 S) rfl T).left := by
    have : IsIso ((selfPullbackLift (𝟙 S) rfl T).left ≫ pullback.fst T.hom (𝟙 S)) := by
      rw [selfPullbackLift_left_fst]; infer_instance
    exact IsIso.of_isIso_comp_right _ (pullback.fst T.hom (𝟙 S))
  have : IsIso ((Over.forget S).map (selfPullbackLift (𝟙 S) rfl T)) := this
  exact isIso_of_reflects_iso _ (Over.forget S)

/-- The canonical lifts are natural in the scheme over `S`. -/
theorem selfPullbackLift_natural {T T' : Over S} (p : T ⟶ T') :
    p ≫ selfPullbackLift s hs T' = selfPullbackLift s hs T ≫ (Over.pullback s).map p := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [selfPullbackLift, Over.pullback_map_left]
  · simp [selfPullbackLift, Over.pullback_map_left]

/-- If composing pullbacks along an endomorphism equal to the identity with `c` is bijective
on every test object, then precomposing `c` with the canonical lift is an isomorphism. -/
theorem selfPullbackLift_comp_isIso {W Z : Over S} (c : (Over.pullback s).obj W ⟶ Z)
    (h : ∀ T : Over S, Function.Bijective (fun p : T ⟶ W => (Over.pullback s).map p ≫ c)) :
    IsIso (selfPullbackLift s hs W ≫ c) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  have heq : (fun x : T ⟶ W => x ≫ selfPullbackLift s hs W ≫ c) =
      (fun y => selfPullbackLift s hs T ≫ y) ∘ (fun p : T ⟶ W => (Over.pullback s).map p ≫ c) := by
    funext x
    simp only [Function.comp_apply]
    rw [← Category.assoc, selfPullbackLift_natural, Category.assoc]
  rw [heq]
  refine Function.Bijective.comp ?_ (h T)
  refine ⟨fun a b hab => (cancel_epi (selfPullbackLift s hs T)).1 hab, fun y => ?_⟩
  exact ⟨inv (selfPullbackLift s hs T) ≫ y, by simp⟩

end SelfPullback

/-- The spectrum of the structure map of a ring over itself is the identity. -/
theorem specAlgebraMap_self (A : Type u) [CommRing A] :
    Spec.algebraMap A A = 𝟙 (Spec (CommRingCat.of A)) := by
  rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

variable (A : Type u) [CommRing A]
  (Z : Over (Spec (CommRingCat.of A))) [LocallyOfFiniteType Z.hom]

/-- The canonical comparison from the affine-chart Weil restriction of `Z` along the identity
extension `A → A` to `Z`: identify the scheme with its pullback along the identity and apply
the counit. -/
def affineChartWeilRestrictionSelfHom : affineChartWeilRestriction A A Z ⟶ Z :=
  selfPullbackLift (Spec.algebraMap A A) (specAlgebraMap_self A) _ ≫
    affineChartWeilRestrictionCounit A A Z

variable [IsSeparated Z.hom]

/-- The comparison with the original scheme is an isomorphism, by the universal property of the
affine-chart Weil restriction. -/
theorem affineChartWeilRestrictionSelfHom_isIso (hZ : HasFiniteAffineNeighborhoods Z.left) :
    IsIso (affineChartWeilRestrictionSelfHom A Z) :=
  selfPullbackLift_comp_isIso _ _ _ fun T =>
    (affineChartWeilRestrictionTestEquiv A A Z hZ T).bijective

/-- Weil restriction along the identity extension `A → A` is canonically isomorphic to the
original scheme. -/
def affineChartWeilRestrictionSelfIso (hZ : HasFiniteAffineNeighborhoods Z.left) :
    affineChartWeilRestriction A A Z ≅ Z :=
  haveI := affineChartWeilRestrictionSelfHom_isIso A Z hZ
  asIso (affineChartWeilRestrictionSelfHom A Z)

end Langlands.AlgebraicGeometry.PointTopology

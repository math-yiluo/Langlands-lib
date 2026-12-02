import Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel

/-!
# Endomorphisms of étale cohomology fixing all pulled-back classes
-/

noncomputable section

universe u wX wY wR

open CategoryTheory AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Cohomology.EtaleBaseChangeFiniteLevel

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable {X : Scheme.{u}} (R : Type u) [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- **Transport of coefficient maps.** Let `g` be an endomorphism of `X` and
`α : g⁻¹ P ⟶ P`, `α' : g⁻¹ P' ⟶ P'` coefficient maps related by an isomorphism `ε : P ≅ P'`.
Then the endomorphism of `H^q(X, P)` given by pullback along `g` with coefficients `α` is the
identity exactly when the one of `H^q(X, P')` with coefficients `α'` is. -/
theorem cohomologyPullbackWithCoefficients_eq_id_iff_of_comm (g : X ⟶ X)
    {P P' : ModuleSheaf X R} (α : (inverseImage g R).obj P ⟶ P)
    (α' : (inverseImage g R).obj P' ⟶ P') (ε : P ≅ P')
    (h : (inverseImage g R).map ε.hom ≫ α' = α ≫ ε.hom) (q : ℕ) :
    cohomologyPullbackWithCoefficients g R q α = 𝟙 _ ↔
      cohomologyPullbackWithCoefficients g R q α' = 𝟙 _ := by
  have key : cohomologyPullbackWithCoefficients g R q α ≫ (cohomology X R q).map ε.hom =
      (cohomology X R q).map ε.hom ≫ cohomologyPullbackWithCoefficients g R q α' := by
    have hn := (cohomologyPullback g R q).naturality ε.hom
    dsimp only [Functor.comp_map, Functor.comp_obj] at hn
    simp only [cohomologyPullbackWithCoefficients, Category.assoc, ← Functor.map_comp, ← h]
    rw [Functor.map_comp, reassoc_of% hn]
  constructor
  · intro hα
    rw [hα, Category.id_comp] at key
    rw [← cancel_epi ((cohomology X R q).map ε.hom), ← key, Category.comp_id]
  · intro hα'
    rw [hα', Category.comp_id] at key
    rw [← cancel_mono ((cohomology X R q).map ε.hom), key, Category.id_comp]

variable {Y S : Scheme.{u}} [HasDerivedCategory.{wY} (ModuleSheaf Y R)]

/-- **An endomorphism over a factorization fixing every pulled-back class is the identity.**
Let `g : X ⟶ X` and `p : X ⟶ Y` with `g ≫ p = p`, and let `π = p ≫ u` for `u : Y ⟶ S`.
For a sheaf `A` on `S`, if the cohomology pullback along `p` onto `H^q(X, p⁻¹ u⁻¹ A)` is
surjective, then pullback along `g` with the canonical coefficient map
`g⁻¹ π⁻¹ A ≅ (g ≫ π)⁻¹ A = π⁻¹ A` is the identity of `H^q(X, π⁻¹ A)`: every class comes from
`Y`, and pulled-back classes are fixed by the composition law for cohomology pullbacks. -/
theorem cohomologyPullbackWithCoefficients_eq_id_of_surjective (g : X ⟶ X) (p : X ⟶ Y)
    (u : Y ⟶ S) (π : X ⟶ S) (hgp : g ≫ p = p) (hpu : p ≫ u = π) (hgπ : g ≫ π = π)
    (A : ModuleSheaf S R) (q : ℕ)
    (hsurj : Function.Surjective ((cohomologyPullback p R q).app ((inverseImage u R).obj A))) :
    cohomologyPullbackWithCoefficients g R q
      ((projectionInverseImageIso R π π g hgπ).hom.app A) = 𝟙 _ := by
  set θ := (projectionInverseImageIso R u π p hpu).hom.app A
  have hfix : cohomologyPullbackWithCoefficients p R q θ ≫
      cohomologyPullbackWithCoefficients g R q
        ((projectionInverseImageIso R π π g hgπ).hom.app A) =
      cohomologyPullbackWithCoefficients p R q θ := by
    rw [cohomologyPullbackWithCoefficients_comp, cohomologyPullbackWithCoefficients_congr R hgp]
    congr 1
    exact projectionInverseImageIso_coherence R g p u p π π hgp hpu hpu hgπ A
  have hs : Function.Surjective (cohomologyPullbackWithCoefficients p R q θ) := by
    have hθ : Function.Bijective ((cohomology X R q).map θ) :=
      (ConcreteCategory.bijective_of_isIso ((cohomology X R q).map θ))
    exact hθ.2.comp hsurj
  ext x
  obtain ⟨y, rfl⟩ := hs x
  exact congrArg (fun φ => φ y) (congrArg (fun φ => ConcreteCategory.hom φ) hfix)

end Langlands.Cohomology.EtaleSmoothProperInertia

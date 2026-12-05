import Langlands.Cohomology.ArtinComparison.BoundedCoveringHomeomorph
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Algebraization of bounded covering algebras from proper GAGA -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- A finite étale scheme together with an identification of its complex points
with a given topological space over the base. -/
structure BoundedCoveringAlgebraization {X : Over (Spec (.of ℂ))}
    [LocallyOfFiniteType X.hom] {T : TopCat} (π : T ⟶ complexPoints X) where
  etaleScheme : X.left.Etale
  finite : IsFinite etaleScheme.hom
  complexPointIso : ((classicalSiteMap X).obj etaleScheme).left ≅ T
  over_base : complexPointIso.hom ≫ π = ((classicalSiteMap X).obj etaleScheme).hom

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

theorem nonempty_boundedCoveringAlgebraization_of_properGAGA
    (hGAGA : ProperFiniteLocallyFreeGAGAStatement)
    {X R : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [Smooth R.hom] [IsProper R.hom]
    (j : X ⟶ R) [IsOpenImmersion j.left] {T : TopCat} {π : T ⟶ complexPoints X}
    (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x}) (hfree : HasLocallyFreeBoundedFunctions j π) :
    Nonempty (BoundedCoveringAlgebraization π) := by
  obtain ⟨B, p, hpFin, hpFlat, hComparison⟩ :=
    hGAGA R (boundedCoveringSheaf j π) (boundedCoveringSheafScalar j π)
      hfree.finiteLocallyFreeAnalyticAlgebra
  let f := pullback.fst j.left p.left
  let g := pullback.snd j.left p.left
  let Y := Over.mk (f ≫ X.hom)
  let q : Y ⟶ X := Over.homMk f
  let i : Y ⟶ B := Over.homMk g (by
    change g ≫ B.hom = f ≫ X.hom
    have hpbase : p.left ≫ R.hom = B.hom := Over.w p
    have hjbase : j.left ≫ R.hom = X.hom := Over.w j
    rw [← hpbase, ← hjbase, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ R.hom) (pullback.condition (f := j.left) (g := p.left)).symm)
  obtain ⟨comparison⟩ := hComparison X Y j q i (IsPullback.of_hasPullback j.left p.left)
  have : IsFinite q.left := inferInstanceAs (IsFinite (pullback.fst j.left p.left))
  have : Flat q.left := inferInstanceAs (Flat (pullback.fst j.left p.left))
  have : Etale f := etale_of_boundedCoveringGAGAComparison q hπ hs hf comparison
  let U := Scheme.Etale.mk f
  have hq : IsLocalHomeomorph (complexMap q) := ((classicalSiteMap X).obj U).prop
  let e := boundedCoveringHomeomorph hπ hs hf comparison hq
  refine ⟨⟨U, ‹IsFinite q.left›, TopCat.isoOfHomeo e.symm, ?_⟩⟩
  ext y
  change π (e.symm y) = complexMap q y
  exact (boundedCoveringHomeomorph_over hπ hs hf comparison hq (e.symm y)).symm.trans
    (congrArg (fun z : complexPoints Y => complexMap q z) (e.apply_symm_apply y))

theorem locallyFreeBoundedFunctionsAlgebraization_of_properGAGA
    (hGAGA : ProperFiniteLocallyFreeGAGAStatement) :
    LocallyFreeBoundedFunctionsAlgebraizationStatement := by
  intro X R _ _ _ j hj T π hπ hs hf hfree
  obtain ⟨hj, _⟩ := hj
  obtain ⟨A⟩ := nonempty_boundedCoveringAlgebraization_of_properGAGA hGAGA j hπ hs hf hfree
  exact ⟨A.etaleScheme, A.finite, A.complexPointIso, A.over_base⟩

end Langlands.Cohomology.ArtinComparison

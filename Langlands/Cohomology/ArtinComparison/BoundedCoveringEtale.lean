import Langlands.AlgebraicGeometry.EtaleClosedFibres
import Langlands.Cohomology.ArtinComparison.BoundedCoveringFibres
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGA

/-! # Étaleness of an algebraization of the bounded holomorphic algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

namespace Langlands.Cohomology.ArtinComparison

variable {X Y R : Over (Spec (.of ℂ))}
variable {j : X ⟶ R} [IsOpenImmersion j.left]
variable {T : TopCat} {π : T ⟶ complexPoints X}

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

/-- Interpreting a covering fibre in the ambient space only changes its equality
predicate, since the base is an open subscheme of the ambient scheme. -/
def boundedCoveringAmbientFibreEquiv (x : complexPoints X) :
    {t : T // coveringAmbientMap j π t = complexMap j x} ≃ {t : T // π t = x} :=
  let hj : IsOpenEmbedding (complexMap j) := isOpenEmbedding_schemePointMap ℂ ℂ j
  Equiv.subtypeEquivRight (fun _ => hj.injective.eq_iff)

theorem etale_of_boundedCoveringGAGAComparison [LocallyOfFiniteType X.hom] (q : Y ⟶ X)
    [IsFinite q.left] [Flat q.left]
    (hπ : IsCoveringMap π) (hs : Function.Surjective π)
    (hf : ∀ x, Finite {t : T // π t = x})
    (comparison : FiniteGAGAComparison (boundedCoveringSheafScalar j π) j q) : Etale q.left := by
  apply Langlands.AlgebraicGeometry.etale_of_finiteFlat_of_splitRationalFibres_app X.hom q.left
  intro U hU a
  obtain ⟨x, rfl⟩ := (complexSectionEvaluate_bijective hU).surjective a
  let F := {t : T // coveringAmbientMap j π t = complexMap j x.1}
  let : Finite F := by
    let := hf x.1
    exact Finite.of_injective _ (boundedCoveringAmbientFibreEquiv (j := j) (π := π) x.1).injective
  let := Fintype.ofFinite F
  refine ⟨Fintype.card F, ⟨?_⟩⟩
  exact (comparison.fibreEquiv U hU x).trans
    ((boundedCoveringFibreEquiv hπ hs hf x.1).trans
      (AlgEquiv.piCongrLeft' ℂ (fun _ : F => ℂ) (Fintype.equivFin F)))

end Langlands.Cohomology.ArtinComparison

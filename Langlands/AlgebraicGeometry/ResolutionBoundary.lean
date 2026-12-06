import Langlands.AlgebraicGeometry.ResolutionGeometry
import Langlands.AlgebraicGeometry.SmoothStalkDomain
import Mathlib.RingTheory.KrullDimension.Field

/-! # Density from the boundary of a resolution -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.AlgebraicGeometry

universe u

/-- A smooth proper model that is an isomorphism over the smooth locus gives a resolution
if all the stalks in its boundary have nonzero Krull dimension. -/
def SmoothLocusResolution.ofBoundaryDimension {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f]
    (π : Y ⟶ X) [Smooth (π ≫ f)] [IsProper π] [IsIso (π ∣_ f.smoothLocus)]
    (hBoundary : ∀ y : Y, π y ∉ f.smoothLocus → ringKrullDim (Y.presheaf.stalk y) ≠ 0) :
    SmoothLocusResolution f where
  source := Y
  hom := π
  smooth := inferInstance
  proper := inferInstance
  isIso_restrict := inferInstance
  dense_preimage := by
    have : IsReduced Y := by
      apply +allowSynthFailures isReduced_of_isReduced_stalk
      intro y
      have hy : y ∈ (π ≫ f).smoothLocus := by rw [(π ≫ f).smoothLocus_eq_top]; trivial
      have := isDomain_stalk_of_mem_smoothLocus (π ≫ f) hy
      infer_instance
    intro y
    let hC : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
    let η := hC.genericPoint
    have hClosure : closure ({η} : Set Y) = irreducibleComponent y :=
      hC.closure_genericPoint isClosed_irreducibleComponent
    have hField : IsField (Y.presheaf.stalk η) :=
      isField_stalk_of_closure_mem_irreducibleComponents Y η
        (hClosure.symm ▸ irreducibleComponent_mem_irreducibleComponents y)
    have hη : η ∈ π ⁻¹ᵁ f.smoothLocus :=
      by_contra fun h ↦ hBoundary η h (ringKrullDim_eq_zero_of_isField hField)
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
      (hClosure.symm ▸ mem_irreducibleComponent)

end Langlands.AlgebraicGeometry

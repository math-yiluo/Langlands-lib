import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Representation.Archimedean.SmoothVectorEnvelopingAction

/-! # Enveloping stability of finite vectors in the canonical quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- An enveloping derivative of a smooth finite vector in an invariant closed subspace
is finite and belongs to the same subspace. -/
def AdelicL2FiniteVectorEnvelopingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (K : Subgroup (AdelicGroupPoints F G)),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    let I := 𝓘(ℝ, smoothModel F d)
    letI : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let R := (canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom
    let action := SmoothVectorEnveloping.envelopingAction R
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
    ∀ (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      IsClosed (V : Set (Lp ℂ 2 (canonicalMeasure F G))) →
      (∀ g, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) →
      ∀ (w : Langlands.Archimedean.smoothVectors I R), w.val ∈ V →
        IsCanonicalL2FiniteVector hG K w.val →
        ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
          (action D w).val ∈ V ∧ IsCanonicalL2FiniteVector hG K (action D w).val

end Langlands.Global

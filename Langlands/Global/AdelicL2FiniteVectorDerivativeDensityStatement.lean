import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.InfiniteAdelicGroupManifold
import Langlands.Representation.Archimedean.CompactSmoothFiniteDensity

/-! # Finite vectors at a fixed level in the canonical derivative topology -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Archimedean Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  RestrictionSplitCentre

/-- Smooth vectors fixed at a finite level can be approximated by compact-finite
vectors of the same closed invariant subspace and level, in the topology of all
archimedean word derivatives. -/
def AdelicL2FiniteVectorDerivativeDensityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (K : Subgroup (AdelicGroupPoints F G))
    (_ : IsCompact (K : Set (AdelicGroupPoints F G)))
    (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    let E := Lp ℂ 2 (canonicalMeasure F G)
    let R := canonicalL2BoundedRightAction hG
    let π := R.comp (ofInfinite F G).toMonoidHom
    let I := 𝓘(ℝ, smoothModel F d)
    let D := DerivativeSmoothVectors I π
    let value (w : D) : E := DerivativeSmoothVectors.toSmooth I π w
    ∀ (V : Submodule ℂ E) (_ : IsClosed (V : Set E))
      (_ : ∀ g x, x ∈ V → R g x ∈ V)
      (L : Subgroup (FiniteAdelicGroupPoints F G))
      (_ : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
      (w : D), value w ∈ V →
      (∀ l ∈ L, R (ofFinite F G l) (value w) = value w) →
      w ∈ closure {u : D | value u ∈ V ∧ IsCanonicalL2FiniteVector hG K (value u) ∧
        ∀ l ∈ L, R (ofFinite F G l) (value u) = value u}

end Langlands.Global

import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicIwasawaStatement
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Unitary.DiscretePart

/-! # Archimedean smoothness of finite vectors in the adelic discrete spectrum -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- A compact-finite, finite-level vector of an irreducible closed canonical quotient
subrepresentation has a norm-smooth orbit under the archimedean group. -/
def AdelicL2FiniteVectorSmoothnessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ∀ V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) V →
      ∀ w ∈ V, IsCanonicalL2FiniteVector hG K w →
        Langlands.Archimedean.IsSmoothVector 𝓘(ℝ, smoothModel F d)
          ((canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom) w

end Langlands.Global

import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemeInvariantForms
import Langlands.Representation.Archimedean.SmoothVectorEnvelopingAction

/-! # Enveloping derivatives on the canonical adelic quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- The enveloping actions on smooth Hilbert vectors and on finite-level smooth functions
preserve the relation of being a representative on the canonical quotient. -/
def CanonicalL2EnvelopingActionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    let I := 𝓘(ℝ, smoothModel F d)
    letI : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let R := (canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom
    let Dv := SmoothVectorEnveloping.envelopingAction R
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
    ∀ (w : Langlands.Archimedean.smoothVectors I R) (f : FinitePlotSmoothRationalFunctions F G),
      IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) (evaluate F G f.val) →
      ((w.val : Lp ℂ 2 (canonicalMeasure F G)) : CanonicalQuotient F G → ℂ)
        =ᵐ[canonicalMeasure F G] (fun q => evaluate F G f.val q.out) →
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        let φ := evaluate F G (actualAdelicEnvelopingAction F G hsmooth D f).val
        IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ ∧
          (((Dv D w).val : Lp ℂ 2 (canonicalMeasure F G)) : CanonicalQuotient F G → ℂ)
            =ᵐ[canonicalMeasure F G] (fun q => φ q.out)

end Langlands.Global

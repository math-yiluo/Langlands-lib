import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.EulerPoincareOrbitalStatement

/-! # Matrix coordinates for smooth bi-finite test functions -/

namespace Langlands.RealReductive.Bridge

open Langlands.LinearLieGroup Langlands.Shimura.ClozelRealPlace
open scoped Manifold ContDiff

set_option autoImplicit false

universe v

/-- Smooth compactly supported bi-finite functions in exponential charts give
matrix test functions, also after multiplication by a scalar. -/
def ClozelMatrixTestStatement : Prop :=
  ∀ (n : ℕ) (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup (MatrixAlgebra n) G) (f : G → ℂ),
    (letI := moduleNormedRing (MatrixAlgebra n)
     letI := moduleNormedAlgebra (MatrixAlgebra n)
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) →
    HasCompactSupport f →
    (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => f ((p.1 : G) * g * (p.2 : G)))).FG →
    ∀ a : ℂ,
      IsTestFunction (fun g => (R.toUnits g : MatrixAlgebra n)) (fun g => a * f g) ∧
      IsBiFinite R.maximalCompact (fun g => a * f g)

end Langlands.RealReductive.Bridge

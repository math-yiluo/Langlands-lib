import Langlands.Representation.Archimedean.HermitianGrading
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.Regular

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A Hermitian grading yields an elliptic regular element for the real points of a connected
reductive group. Ellipticity uses the centralizer in the zero group. -/
def HermitianEllipticRegularStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → Nonempty (HermitianGrading R.harishChandraPair) →
    ∃ γ : G, R.IsEllipticRegular γ

end Langlands.RealReductive

import Langlands.Endoscopy.TwistedTransferFactor.GeometricProjection
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLattice
import Langlands.GroupScheme.Reductive.Pinning

/-! # Integral kernel and dual image in geometric pinned coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup CentreLattice Multiplicative
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The integral quotient at a geometric pinning and its dual on complex points.
The kernel is the actual coroot span and can be nonsaturated. -/
def GeometricCorootStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G)
    (P : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (π : cocharacterLattice P.torus →ₗ[ℤ] fundamentalGroup F G K hG),
    IsGeometricProjection hG P.inclusion π →
    LinearMap.ker π = P.rootDatum.corootSpan ℤ ∧
    Function.Injective (pull π) ∧
    ∀ t, t ∈ (pull π).range ↔ ∀ y ∈ P.rootDatum.corootSpan ℤ, t (ofAdd y) = 1

end Langlands.Endoscopy.TwistedTransferFactor

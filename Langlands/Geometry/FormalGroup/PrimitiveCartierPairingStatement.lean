import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement
import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.DieudonneCovectors
open GroupScheme.HomScheme GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates
open FiniteDieudonneRealization
attribute [local instance] coordinateCharP

/-- The contravariant Cartier pairing, with adjunctions on fraction representatives. -/
def PrimitiveCartierPairingStatement (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : Prop :=
  ∃ e : ∀ T : FinitePGroupScheme p k, ↥(ofGroupScheme p k T.dual.G) ≃ₗ[WittVector p k]
      (↥(ofGroupScheme p k T.G) →ₗ[WittVector p k] TorsionValues p k),
    (∀ (T : FinitePGroupScheme p k) (y : ofGroupScheme p k T.dual.G)
        (x : ofGroupScheme p k T.G) (z : FractionRing (WittVector p k)),
      (e T y (verschiebung p k (hopfAlgebra T.G.toGrp) x) = fractionClass z →
        e T (frobenius p k (hopfAlgebra T.dual.G.toGrp) y) x =
          fractionClass (WittVector.FractionRing.frobenius p k z)) ∧
      (e T y (frobenius p k (hopfAlgebra T.G.toGrp) x) = fractionClass z →
        e T (verschiebung p k (hopfAlgebra T.dual.G.toGrp) y) x =
          fractionClass ((WittVector.FractionRing.frobenius p k).symm z))) ∧
    ∀ (T U : FinitePGroupScheme p k) (f : T.G ⟶ U.G) (y : ofGroupScheme p k T.dual.G),
      e U (pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) y) =
        (e T y).comp (pullbackCovector p k f)

end Langlands.DieudonneCovectors
end

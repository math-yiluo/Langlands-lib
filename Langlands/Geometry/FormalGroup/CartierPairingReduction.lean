import Langlands.Geometry.FormalGroup.PrimitiveCartierPairingStatement
import Langlands.Geometry.FormalGroup.CartierCovectorDual
import Langlands.Geometry.FormalGroup.CartierTorsionEmbedding

/-! # Reduction of the pairing to an injective covector comparison -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.HomScheme GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates
attribute [local instance] coordinateCharP

/-- A natural injection of the covector-valued linear dual into primitive covectors
on the Cartier dual, intertwining the two operators. -/
def HasInjectiveComparison (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : Prop :=
  ∃ b : ∀ T : FinitePGroupScheme p k,
      (↥(ofGroupScheme p k T.G) →ₗ[WittVector p k] WittCovector.EventuallyZero p k k) →ₗ[WittVector p k]
        ↥(ofGroupScheme p k T.dual.G),
    (∀ T, Function.Injective (b T)) ∧
    (∀ (T : FinitePGroupScheme p k)
        (u : (↥(ofGroupScheme p k T.G) →ₗ[WittVector p k] WittCovector.EventuallyZero p k k)),
      b T (dualF p k (verschiebung p k (hopfAlgebra T.G.toGrp)) u) =
        frobenius p k (hopfAlgebra T.dual.G.toGrp) (b T u) ∧
      b T (dualV p k (frobenius p k (hopfAlgebra T.G.toGrp)) u) =
        verschiebung p k (hopfAlgebra T.dual.G.toGrp) (b T u)) ∧
    ∀ (T U : FinitePGroupScheme p k) (f : T.G ⟶ U.G)
        (u : (↥(ofGroupScheme p k T.G) →ₗ[WittVector p k] WittCovector.EventuallyZero p k k)),
      b U (u.comp (pullbackCovector p k f)) =
        pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) (b T u)

/-- The comparison needs only an upper bound on the length on the Cartier dual side. -/
def PairingReductionStatement (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : Prop :=
  TorsionEmbeddingStatement (WittVector p k) → WittCovector.PerfectFieldCovectorStatement p k →
  (∀ T : FinitePGroupScheme p k, IsFiniteLength (WittVector p k) (↥(ofGroupScheme p k T.G)) ∧
      Module.length (WittVector p k) (↥(ofGroupScheme p k T.dual.G)) ≤
        Module.length (WittVector p k) (↥(ofGroupScheme p k T.G))) →
  HasInjectiveComparison p k → PrimitiveCartierPairingStatement p k

end Langlands.DieudonneCovectors.CartierDual
end

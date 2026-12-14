import Langlands.Geometry.FormalGroup.CartierPairingBidual
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineReconstructionProof

/-! # The perfect Cartier pairing on primitive Witt covectors -/

set_option autoImplicit false

universe u
namespace Langlands.DieudonneCovectors

/-- Perfect Cartier pairing with fraction-valued adjunctions and naturality. -/
theorem primitiveCartierPairing (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : PrimitiveCartierPairingStatement p k :=
  CartierDual.pairing_of_reconstruction p k (primitiveAffinePointReconstruction p k)

end Langlands.DieudonneCovectors

import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates

/-! # Codimension of the positive Borel in finite Lie coordinates -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- Over every extension field, twice the codimension of the positive Borel
Lie algebra is the difference between the Lie dimension and the torus rank. -/
def DiscBorelCodimensionStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n)
    (K : Type u) [Field K] [Algebra k K],
    let W := ((Dynamic.parabolic p.positiveGm).lie K).map (C.equiv (.of k K)).toLinearMap
    n = Module.finrank ℤ (characterLattice p.torus) +
      2 * Module.finrank K ((Fin n → K) ⧸ W)

end Langlands.Ngo.Local


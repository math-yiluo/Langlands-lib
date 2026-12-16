import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.StabilizerTransport

/-! # Testing Lie regularity by a geometric stabilizer -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

/-- The dimension test at the underlying point agrees with the one for the
actual stabilizer of a one-point family, including any field-valued point.
For the adjoint action in good characteristic this also tests the regular open. -/
def LieRegularGeometricStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    {T : Over (Spec (CommRingCat.of k))} [Subsingleton T.left]
    (x : T ⟶ Lie.vectorScheme G) (t : T.left),
    let regular := topologicalKrullDim (fibreGroup b x).X.left =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)
    (x.left t ∈ lieRegularSet p b ↔ regular) ∧
    (x.left t ∈ lieRegular p b → regular) ∧
    (GoodCharacteristic k p.base → Lie.RepresentsAdjoint G b →
      (x.left t ∈ lieRegular p b ↔ regular))

end Langlands.Ngo

#check Langlands.Ngo.LieRegularGeometricStatement
#print axioms Langlands.Ngo.LieRegularGeometricStatement

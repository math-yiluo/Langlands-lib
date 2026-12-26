import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.MW.LeviCoset
import Langlands.Endoscopy.MW.LeviCentralizer

/-! Rational conjugacy into a Galois-invariant geometric Levi class. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor GaloisPointComparison

/-- A rational ambient point geometrically conjugate to an invariant Levi
class with commutative ambient stabilizer has a rational conjugate in that
same Levi class. The coset of the given geometric conjugator descends. -/
def LeviOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G}, FiniteGeometricOuterOrder α → ∀ L : LeviSpace α,
    let β := L.origin.actM
    let j := L.normInclusion
    let A := rationalTwist (geometricTwist α)
    let B := rationalTwist (geometricTwist β)
    let up := rationalExtend F (AlgebraicClosure F)
    ∀ p : rationalPoints (geometricGroup L.M), InvariantClass β p →
      ∀ (q : rationalPoints G) (x : rationalPoints (geometricGroup G)),
        A.conj x (up G q) = j.geometric p → IsMulCommutative (A.centralizer (up G q)) →
        A.centralizer (j.geometric p) ≤ L.toParabolicPair.geometricLevi ∧
        (∀ σ, x⁻¹ * rationalConjugate F (AlgebraicClosure F) G σ x ∈
          L.toParabolicPair.geometricLevi) ∧
        ∃ (g : rationalPoints G) (m : rationalPoints L.M),
          (rationalTwist α).conj g q = j.rational m ∧
          (∃ a, B.conj a p = up L.M m) ∧ IsMulCommutative (B.centralizer (up L.M m))

end Langlands.Endoscopy.MW

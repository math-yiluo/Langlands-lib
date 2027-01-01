import Langlands.Endoscopy.MW.KNorm

/-! # The semisimple and strongly regular loci across real components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
attribute [local instance] componentAffine componentFiniteType geometricAffine

/-- Both loci can be tested geometrically in any component. They are
unions of geometric conjugacy classes in the tagged real point set. -/
def KClassLociStatement : Prop :=
  ∀ (K : KSpace) (p : K.points),
    (∀ i, (K.Semisimple p ↔ TwistedSemisimple (geometricTwist (K.θ i)) (K.geomPoint i p)) ∧
      (K.StronglyRegular p ↔ Nonempty (RegularModel (geometricTwist (K.θ i)) (K.geomPoint i p)))) ∧
    ∀ q, K.Conjugate p q →
      (K.Semisimple p ↔ K.Semisimple q) ∧ (K.StronglyRegular p ↔ K.StronglyRegular q)

end Langlands.Endoscopy.MW

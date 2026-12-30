import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariski

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

/-- Closedness of the twisted class of a point preserving a Borel pair,
with arbitrary twisting automorphism. -/
def TwistedClassZariskiClosedGeneralStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ θ : G ≅ G,
    ∀ p : rationalPoints G,
    (∃ (B : GroupScheme (Spec (CommRingCat.of k)))
      (T : CommGroupScheme (Spec (CommRingCat.of k)))
      (i : B ⟶ G) (j : T.toGrp ⟶ G), IsBorelPair i j ∧
        ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
          i ≫ (adjointAt θ p).hom = e.hom ≫ i ∧ j ≫ (adjointAt θ p).hom = d.hom ≫ j) →
    ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ y : rationalPoints G,
      y.left (IsLocalRing.closedPoint k) ∈ Z ↔ ∃ g, y = (rationalTwist θ).conj g p

end Langlands.Endoscopy.SimultaneousTransfer

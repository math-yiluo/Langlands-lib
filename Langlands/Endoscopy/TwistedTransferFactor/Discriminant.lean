import Langlands.Endoscopy.Transfer.Matching

/-! # Geometric invariance of the twisted discriminant -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u

/-- The determinant on the moving quotient is invariant under geometric twisted conjugacy.
The factor `ΔIV` also ignores an auxiliary central translation. -/
def DiscriminantStatement : Prop :=
  (∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (α : G ≅ G)
    (p q : rationalPoints G), geometricConjugate α p q →
      movingDet (adjointDifferential α p) = movingDet (adjointDifferential α q)) ∧
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (α : G ≅ G) {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)
    (δ ε : Regular φ) (c : rationalPoints E.C.toGrp) (p q : Regular α),
    geometricConjugate φ (E.includeCenter c * δ.val) ε.val → geometricConjugate α p.val q.val →
      Transfer.deltaIV α E δ p = Transfer.deltaIV α E ε q

end Langlands.Endoscopy.TwistedTransferFactor

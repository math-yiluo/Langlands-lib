import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.GaloisPointRational

/-! # Rationality of a stable twisted orbit with maximal torus stabilizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer

/-- In a quasi-split group over a characteristic-zero field a Galois-stable
geometric twisted orbit whose full stabilizer on geometric points is a maximal
torus has a rational representative. -/
def ToralOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsQuasiSplit G → ∀ α : G ≅ G,
    let K := AlgebraicClosure F
    let B := rationalTwist ((baseChange (toAlgebraicClosure F)).mapIso α)
    ∀ (a : rationalPoints (baseChanged F K G))
      {T : CommGroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ baseChanged F K G),
      IsMaximalTorus i → B.centralizer a = (rationalPoints.map i).range →
      (∀ σ, ∃ x, B.conj x a = rationalConjugate F K G σ a) →
      ∃ p x, B.conj x a = rationalExtend F K G p

end Langlands.Endoscopy.MW

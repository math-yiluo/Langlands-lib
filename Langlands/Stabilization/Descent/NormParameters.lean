import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm

/-! # Geometric parameters above a twisted conjugacy class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy.SimultaneousTransfer

universe u

/-- The points of the endoscopic torus coming from the class of `p`.
The origin on the endoscopic side is not included in the parameter. -/
def normParameters {K : Type u} [Field K]
    {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ) (p : rationalPoints G) :
    Set (rationalPoints N.Q.torus.toGrp) :=
  {u | ∃ t x, N.ξPoints t = u ∧ (rationalTwist α).conj x (N.sourceT t * N.e) = p}

/-- Geometric finiteness in MW VI.5.1, before passage to the endoscopic Weyl quotient. -/
def NormParametersStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (G H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (N : NormChart α θ),
    (∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
      (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r) →
    ∀ p : rationalPoints G, (normParameters N p).Finite

end Langlands.Stabilization.Descent

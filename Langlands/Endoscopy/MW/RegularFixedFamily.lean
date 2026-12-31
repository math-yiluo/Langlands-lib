import Langlands.Endoscopy.TwistedTransferFactor.Setup

/-! # A family in the full stabilizer through a regular point's central correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor
universe u

/-- Each point of a commutative twisted stabilizer on the semisimple locus
is a fixed central element times a point joined to one by a torus family. -/
def RegularFixedFamilyStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G) (a : P.Iso P),
    a.groupIso = adjointAt θ e → (∃ n : ℕ, 0 < n ∧ Aut.of a.torusIso ^ n = 1) →
    ∀ p, PreservesPair θ p → ∀ {Z : GroupScheme (Spec (CommRingCat.of k))}
    [IsCommMonObj Z.X] (i : Z ⟶ G),
    (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i →
    ∀ g : rationalPoints G, rationalPoints.map (adjointAt θ p).hom g = g →
    ∃ z ∈ Subgroup.center (rationalPoints G), rationalPoints.map θ.hom z = z ∧
      ∃ (u : rationalPoints P.torus.toGrp) (h : P.torus.X ⟶ G.X),
        h ≫ (adjointAt θ p).hom.hom.hom = h ∧ (1 : rationalPoints P.torus.toGrp) ≫ h = 1 ∧
        z * (u ≫ h) = g

end Langlands.Endoscopy.MW

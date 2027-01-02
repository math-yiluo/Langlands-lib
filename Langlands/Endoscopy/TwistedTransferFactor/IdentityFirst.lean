import Langlands.Endoscopy.TwistedTransferFactor.CanonicalFirst

/-! # The improved first factor at the identity twist -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Existence of an ordinary splitting witness gives a twisted frame for
the identity action. Its canonical improved first factor is the LS first factor. -/
def IdentityFirstStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
      [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) a.cover)
      (A : splitCharacters F (AlgebraicClosure F) a.torus → (AlgebraicClosure F)ˣ)
      (sT : Multiplicative (a.lattice (AlgebraicClosure F)) →* ℂˣ),
    (∃ v, IsDeltaIValue F (AlgebraicClosure F) a d A sT v) →
    ∃ (B : TwistedPinning d (Iso.refl a.cover))
      (b : splitCharacters F (AlgebraicClosure F) a.scTorus → (AlgebraicClosure F)ˣ),
      (∀ x ∈ rootFinset (AlgebraicClosure F) a.inclusion,
        b (characterLattice.precompose
          ((CommGroupScheme.baseChange (toAlgebraicClosure F)).map a.scToTorus) x) = A x) ∧
      Nonempty (SplittingFrame B (Iso.refl a.scTorus) a.scInclusion b) ∧
      ∀ X : SplittingFrame B (Iso.refl a.scTorus) a.scInclusion b,
        let s := scRestriction F (AlgebraicClosure F) a sT
        (∃! z, X.IsFirst s z) ∧ ∀ z, X.IsFirst s z →
          z.value = deltaI F (AlgebraicClosure F) a d A sT

end Langlands.Endoscopy.TwistedTransferFactor

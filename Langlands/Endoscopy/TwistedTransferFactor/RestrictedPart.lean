import Langlands.Endoscopy.TwistedTransferFactor.CorootFibre
import Langlands.Endoscopy.TransferFactor.ADataChangeEvaluation

/-! # The splitting product over the restricted roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus Rigid

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The absolute inversion product is the image of the restricted inversion product
with the coroot norm. Only agreement of the scalar arguments on roots is needed. -/
def RestrictedPartStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (g : ADataChange.Gauge
      (characterLattice.galoisRepresentation F K (subgroup θ)) X.restrictedSet),
    X.IsGauge g → ∀ y, X.IsCorootNorm y → ∀ (b : splitCharacters F K T → Kˣ)
      (A : splitCharacters F K (subgroup θ) → Kˣ),
    (∀ j, b (transportedRoot d X.e j) = A (X.restriction j)) →
    ∀ σ : K ≃ₐ[F] K, splittingTorusPart d b X.e σ =
      onPoints K (FixedTorus.inclusion θ) (g.delta (fun x => cocharacterEval (y x) (A x)) σ)

end Langlands.Endoscopy.TwistedTransferFactor

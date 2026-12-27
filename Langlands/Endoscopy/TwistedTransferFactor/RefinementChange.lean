import Langlands.Endoscopy.TwistedTransferFactor.RestrictedPart
import Langlands.Endoscopy.TwistedTransferFactor.RefinedSplitting

/-! # Variation of the refined splitting class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Two refined classes differ by the class of the inversion cocycle of the ratios
of the restricted data, evaluated on the coroot norms. The frames may differ. -/
def RefinementChangeStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a a' : splitCharacters F K T → Kˣ},
    B.GaloisEquivariant → Model K θ (FixedTorus.inclusion θ) →
    ∀ (X : SplittingFrame B θ i a) (Y : SplittingFrame B θ i a'),
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    ∀ (g : ADataChange.Gauge ρ X.restrictedSet) (D : ADataChange.Family ρ X.restrictedSet (subgroup θ))
      (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))),
    X.IsGauge g → X.IsCorootNorm D.y → ∀ (A A' : splitCharacters F K (subgroup θ) → Kˣ),
    (∀ j, a (transportedRoot d X.e j) = A (X.restriction j)) →
    (∀ j, a' (transportedRoot d X.e j) = A' (X.restriction j)) →
    (∀ x ∈ X.restrictedSet, D.b x = A' x / A x) →
    ∀ c c', X.IsRefinement (FixedTorus.inclusion θ) c → Y.IsRefinement (FixedTorus.inclusion θ) c' →
      c' = c * D.changeClass g ho

end Langlands.Endoscopy.TwistedTransferFactor

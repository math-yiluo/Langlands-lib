import Langlands.Endoscopy.TwistedTransferFactor.NormMultiplier
import Langlands.Endoscopy.TwistedTransferFactor.NormRational

/-! # χ-data changes on the quotient of a twisted splitting frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality SplittingFrame

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Existence of the quotient and the pairing formula for every norm projection.
Only density is required of the projection for the orbit comparison. -/
def FrameMultiplierStatement : Prop :=
  ∀ {F K W : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
    {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {pair : TorusPairingFamily F K W},
    DenseRange q → Toral.IsTorusCorrespondence F K q art pair →
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    (∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ U), IsNormProjection θ p) ∧
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ U), IsNormProjection θ p →
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    let τ := characterLattice.galoisRepresentation F K U
    ∃ N : splitCharacters F K (subgroup θ) → splitCharacters F K U,
      (∀ x, normPullback K p (N x) = X.rootSum x) ∧
      ∀ t : TorusPoints K T, RationalModuloTwist K θ t →
      (∃! y : Lie.AffinePoints U.toGrp F, rationalBaseChangePoint F K U y = normPoint K p t) ∧
      ∀ y : Lie.AffinePoints U.toGrp F, rationalBaseChangePoint F K U y = normPoint K p t →
      ∀ s : DualPoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
      GaloisModuloTwist K θ s →
      let D := X.rootValues t s
      let R := indivisible D.R
      SignedIndex ρ τ R (fun _ => 1) N ∧
      SignedIndex ρ τ R D.gScale (scaledRoot N D.gScale) ∧
      SignedIndex ρ τ R D.hScale (scaledRoot N D.hScale) ∧
      ∀ A, D.Regular → IsADatum ρ D.R A →
        ∃ C : OrbitChoices (splitCharacters F K (subgroup θ)) W,
          IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ ∧ D.PairedChange q art pair ρ A U y N C

end Langlands.Endoscopy.TwistedTransferFactor

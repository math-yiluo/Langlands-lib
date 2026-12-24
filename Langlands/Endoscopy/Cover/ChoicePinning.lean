import Langlands.Endoscopy.Cover.RootPinning
import Langlands.Endoscopy.Cover.FactorNormalization
import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal

/-! # The genuine pinning function for a quasi-split choice -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- For a regular matching choice with the inverse datum, construct the root
extension, descend the pinning value and compare the first two classical terms. -/
def ChoicePinningStatement : Prop :=
  ComparisonRootsStatement.{u} → DifferenceCoverStatement.{u} → VerticalCharacterStatement.{u,u} →
  RootPinningStatement.{u} → ConjugatingIsoMaximalTorusStatement.{u} →
  TransferFactor.Weil.DeltaIADataChangeStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' →
    TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      IsIso c.embedding →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      let A := choiceWithTorus a₀ c.inclusion c.isMaximal
      (∀ α ∈ S, rootValue (pointValues F K c.torus c.image) α ≠ 1) →
      ∃ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
        (hS : IsGaloisRootSet ρ S),
        let B := CoverDatum.ofRootSet hT hS
        ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (Lie.AffinePoints c.torus.toGrp F),
          E.inl = B.inl ∧ E.rightHom = B.projection ∧
          (∃! θ, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ) ∧
          (∃! P, B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) P) ∧
          ∀ P, B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) P →
            P ∈ genuineSpace E (rootsOfUnity 2 ℂ).subtype ∧
            (∀ b, IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG
              { c with aData := b } → B.HasRootPinning c.image b (deltaI F K A d b c.sT) P) ∧
            ∀ θ, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ →
              ∀ y, E.rightHom y = c.image → P y ≠ 0 ∧
                (P y)⁻¹ * (θ y : ℂ) = choiceDeltaI a₀ d c * choiceDeltaII c

end Langlands.Endoscopy.Cover

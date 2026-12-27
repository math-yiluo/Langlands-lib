import Langlands.Endoscopy.Cover.AbsoluteEmbedding
import Langlands.Endoscopy.Cover.AlignedComparison
import Langlands.Endoscopy.Cover.OrbitSquare

/-! # The relative position and comparison for a classical choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- Construct the two labels, the ratio parameter, and both covered maps
for the χ-coordinates of an aligned choice. Apply the comparison to the
resulting position for each additional parameter. -/
def ChoicePositionStatement : Prop :=
  AbsoluteEmbeddingStatement.{u} → TitsParameterStatement.{u} → OrbitSquareStatement.{u} →
  AlignedComparisonStatement.{u} → CharacterSquareStatement.{u} →
  TransferFactor.Weil.DeltaIChoiceValueEqStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →ₜ* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' →
    TransferFactor.Weil.IsQuasiSplitTransferData D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D' q.toMonoidHom a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      IsIso c.embedding →
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F F) c.image = γG →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let τ := cocharacterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      let A := choiceWithTorus a₀ c.inclusion c.isMaximal
      (∀ α ∈ S, rootValue (pointValues F K c.torus c.image) α ≠ 1) →
      (∀ α ∈ pairingRootFinset c.rootDatum,
        Continuous fun w : plusStabilizer q.toMonoidHom ρ α => c.weilChi α w) →
      c.dualTorus c.sT = D.s⁻¹ ∧ choiceDeltaIIIOne a₀ γG c = 1 ∧
      ∃ a, IsDeltaIIITwoCocycle D' c.rootDatum c.base c.rootDatumH c.baseH ρ τ q.toMonoidHom
        c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH a ∧
        let η₃ := (pair c.torus a).comp Abelianization.of
        choiceDeltaIIITwo D' q.toMonoidHom pair s₀ sH c = (η₃ c.image : ℂ) ∧
        ∃ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
          (hS : IsGaloisRootSet ρ S),
          let B := CoverDatum.ofRootSet hT hS
          ∃ E : GroupExtension (rootsOfUnity 2 ℂ) B.DoubleCover (Lie.AffinePoints c.torus.toGrp F),
            E.inl = B.inl ∧ E.rightHom = B.projection ∧
            ∃ θ P, B.HasAlgebraicChiCharacter (c.chi ∘ Subtype.val) θ ∧
              B.HasRootPinning c.image c.aData (deltaI F K A d c.aData c.sT) P ∧
              ∃ cG cH : W → ComplexGL L.n,
                let Gcoord := ChiCoordinates L.group c.rootDatum c.base ρ τ q.toMonoidHom
                  c.weilChi c.dualTorus c.rootHom s₀ cG
                let Hcoord := ChiCoordinates D'.group c.rootDatumH c.baseH ρ τ q.toMonoidHom
                  c.weilChi c.dualTorus c.rootHomH sH cH
                (∀ w, cH w = c.dualTorus (a w) * cG w) ∧
                (∃ rG mG, Gcoord rG mG) ∧ (∃ rH mH, Hcoord rH mH) ∧
                ∀ rG mG rH mH, Gcoord rG mG → Hcoord rH mH →
                  ∃ tG tH : TwoCocycle τ,
                    HasTitsLabel c.rootDatum c.base tG ∧ HasTitsLabel c.rootDatumH c.baseH tH ∧
                    (tG / tH) ^ 2 = 1 ∧
                    ∃ r : ParameterCochain (tG / tH) q,
                      (∀ w, AnalyticDual.character τ (r.val w) = rG w / rH w) ∧
                      ∃ J : AnalyticDual τ →* L.group, Topology.IsEmbedding J ∧
                        (∀ z, (J z).val = (c.dualTorus (AnalyticDual.character τ z), 1)) ∧
                        let p := (MonoidHom.snd (ComplexGL L.n) W).comp L.group.subtype
                        ∃ g : weilPullback tG q →ₜ* L.group,
                          IsTorusLMap p J g ∧ Function.Injective g ∧
                          (∀ w, coveredSection g w = mG w * s₀ w) ∧
                          ∀ (tx : TwoCocycle τ) (u₀ : ParameterCochain tx q),
                            ∃ h : weilPullback (tH * tx) q →ₜ* L.group,
                              IsTorusLMap p J h ∧ Function.Injective h ∧
                              (∀ w, coveredSection h w =
                                c.dualTorus ((AnalyticDual.character τ (u₀.val w))⁻¹) *
                                  (mH w * sH w)) ∧
                              ∀ (M : ordinaryCocycles τ q →* (TorusPoints F c.torus →ₜ* ℂˣ))
                                (hM : IsOrdinaryTorusLLC τ q M) (hd : BoundedCochainLifting τ q),
                                (∀ z, (M z).toMonoidHom = (pair c.torus
                                  (fun w => AnalyticDual.character τ (z.val w))).comp Abelianization.of) →
                                ComparesAtPosition r u₀ J g h E θ c.image P
                                  (pinnedWithoutIV D' q.toMonoidHom a₀ d pair s₀ sH γG c) M hM hd

end Langlands.Endoscopy.Cover

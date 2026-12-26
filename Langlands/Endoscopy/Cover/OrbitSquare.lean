import Langlands.Endoscopy.Cover.ComparisonMatrices
import Langlands.Endoscopy.Cover.DifferenceCover
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # The square of the classical χ-cochain ratio on the signed root cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- On every lift, the orbit product squared is the ordinary pairing of the
squared ratio. The two classical coordinates can have independent choices. -/
def OrbitSquareStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsQuasiSplitChoice D q a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
      let ρ := characterLattice.galoisRepresentation F K c.torus
      let τ := cocharacterLattice.galoisRepresentation F K c.torus
      let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
      ∀ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp)
        (hS : IsGaloisRootSet ρ S),
        let B := CoverDatum.ofRootSet hT hS
        ∀ cG cH rG mG rH mH,
          ChiCoordinates L.group c.rootDatum c.base ρ τ q c.weilChi c.dualTorus c.rootHom s₀
            cG rG mG →
          ChiCoordinates D.group c.rootDatumH c.baseH ρ τ q c.weilChi c.dualTorus c.rootHomH sH
            cH rH mH →
          IsDualCocycle q τ (fun w => (rG w / rH w) ^ 2) ∧
          ∀ v : B.lifts, B.orbitProduct (c.chi ∘ Subtype.val) v ^ 2 =
            pair c.torus (fun w => (rG w / rH w) ^ 2) (Abelianization.of (B.forgetLift v))

end Langlands.Endoscopy.Cover

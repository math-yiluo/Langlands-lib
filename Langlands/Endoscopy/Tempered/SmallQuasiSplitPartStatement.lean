import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingCoherence
import Langlands.Endoscopy.Weighted.TorusExponential
import Langlands.Endoscopy.LieKernel.Analysis

/-! # The quasi-split part of the relative factor near the identity -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie TransferFactor Filter _root_.Topology LocalDuality Data Parameter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace ChartRows

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Vary the rational torus point and the `a`-data, fixing both sets of
root data, both splittings and the χ-data. -/
def withPointData (c : QuasiSplitChoice F K L G H)
    (p : Lie.AffinePoints c.torusH.toGrp F) (a : splitCharacters F K c.torus → Kˣ) :
    QuasiSplitChoice F K L G H :=
  { c with point := p, aData := a }

/-- Local hypotheses for the two character factors at a fixed torus.
Continuity of the torus pairing is needed only for one comparison cocycle. -/
def ToralAuxiliary [TopologicalSpace F] [TopologicalSpace K]
    {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (pair : TorusPairingFamily F K W) (s₀ sH : W → ComplexGL L.n)
    (c : QuasiSplitChoice F K L G H) : Prop :=
  letI : IsAffineHom c.torus.toGrp.X.hom := c.isMaximal.2.1.isAffineHom
  let X := characterLattice.galoisRepresentation F K c.torus
  let Y := cocharacterLattice.galoisRepresentation F K c.torus
  IsChiDatum X (rootFinset K c.inclusion) c.chi ∧
  IsContinuousChiDatum X (rootFinset K c.inclusion) c.chi ∧
  IsChiEmbeddingCoherent L.group c.rootDatum c.base X Y q c.weilChi c.dualTorus c.rootHom s₀ ∧
  IsChiEmbeddingCoherent D.group c.rootDatumH c.baseH X Y q c.weilChi c.dualTorus c.rootHomH sH ∧
  (∃ v, IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH X Y q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH v) ∧
  ∃ b, IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH X Y q
      c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH b ∧
    Continuous (fun t : rationalPoints c.torus.toGrp =>
      pair c.torus b (Abelianization.of (rationalCoeffEquiv F c.torus.toGrp t)))

end ChartRows

open ChartRows

/-- On a fixed torus the contributions of `Δ_II` and `Δ_III₂` disappear
simultaneously for small exponential images and differential `a`-data. -/
def SmallQuasiSplitPartStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K] [Algebra F K]
    [IsSepClosure F K], Continuous (algebraMap F K) →
    ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
      {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
      (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
      [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
      (pair : TorusPairingFamily F K W) (s₀ sH : W → ComplexGL L.n)
      (c : QuasiSplitChoice F K L G H), ToralAuxiliary D q pair s₀ sH c →
      letI : IsAffineHom c.torus.toGrp.X.hom := c.isMaximal.2.1.isAffineHom
      let X := characterLattice.galoisRepresentation F K c.torus
      let Y := cocharacterLattice.galoisRepresentation F K c.torus
      ∀ᶠ Z in 𝓝 (0 : Space c.torus.toGrp), ∀ t, IsLieExponential c.torus.toGrp Z t →
        ∀ p : Lie.AffinePoints c.torusH.toGrp F,
        pointImage c.embedding p = rationalCoeffEquiv F c.torus.toGrp t →
        ∀ a, IsADatum X (rootFinset K c.inclusion) a →
        (∀ α ∈ rootFinset K c.inclusion, (a α : K) = torusDifferential K c.torus α Z) →
        deltaIIOf K c.inclusion c.inclusionH c.embedding a c.chi p = 1 ∧
        IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH X Y q (pair c.torus)
          (Abelianization.of (pointImage c.embedding p)) c.weilChi c.dualTorus c.rootHom
          c.rootHomH s₀ sH 1 ∧
        ∀ v : AbsoluteValue F ℝ, deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v (withPointData c p a) =
          (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc a c.sT : ℂ) *
            (deltaIVOf K v c.inclusion c.inclusionH c.embedding p : ℂ)

end Langlands.Endoscopy.Tempered

import Langlands.Endoscopy.Cover.AuxiliaryThird
import Langlands.Endoscopy.Cover.ClassicalPrime

/-! # The four-term product on an auxiliary extension -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Endoscopy.TransferFactor
open Langlands.Endoscopy.TwistedTransferFactor
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (Z : ZExtension H) (z : CentralPairing.Cochain K W Z.isZExtension.source_reductive)
  (b : rationalPoints Z.H) (δ : affinePoints G (CommAlgCat.of F F))

/-- Compute the last term on the inverse image of the endoscopic torus. The
first three terms use the choice downstairs. The central correction enters
only via the parameter, before applying the torus correspondence. -/
def IsAuxiliaryValue (c : QuasiSplitChoice F K L G H) (v : ℂ) : Prop :=
  ∃ a, IsDeltaIIITwoCocycle D' c.rootDatum c.base c.rootDatumH c.baseH
    (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
    c.rootHom c.rootHomH s₀ sH a ∧
  ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (k : U.toGrp ⟶ Z.H)
    (hk : IsMaximalTorus k) (r : U ⟶ c.torusH),
    SubgroupFunctor.range k = (SubgroupFunctor.range c.inclusionH).comap Z.p ∧
    k ≫ Z.p = CommGroupScheme.groupHom r ≫ c.inclusionH ∧
    ∃ y : rationalPoints U.toGrp, rationalPoints.map k y = b ∧
      let t := GaloisPointComparison.rationalCoeffEquiv F U.toGrp y
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom r) (CommAlgCat.of F F) t = c.point ∧
      v = choiceDeltaI a₀ d c * choiceDeltaII c * choiceDeltaIIIOne a₀ δ c *
        (pair U (auxiliaryCocycle Z k hk.1 (r ≫ c.embedding) a z) (Abelianization.of t) : ℂ)

/-- Prime factor in ordinary splitting coordinates for the auxiliary group,
using the inverse datum. Extend by zero off the admissible strongly regular locus. -/
def classicalZPrime : ℂ :=
  if h : ∃ v, IsStronglyRegularPoint F K δ ∧
      ∃ c, IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH (zProjection Z b) δ c ∧
        IsAuxiliaryValue D' q a₀ d pair s₀ sH Z z b δ c v then h.choose
  else 0

end

/-- The auxiliary four-term product exists at every admissible choice and is
independent of all representatives. It equals the classical prime factor on
the image times the character of the central correction. -/
def AuxiliaryFactorStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsInverseDatum D D' → TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ d dG dH ℓ pair art jH s₀ sH →
    ∀ (Z : ZExtension H) z ν, CentralPairing.ViaTorus q pair Z.isZExtension.source_reductive z ν →
      let f := classicalPrime D' q a₀ d dG dH ℓ pair art jH s₀ sH
      let g := classicalZPrime D' q a₀ d dG dH ℓ pair art jH s₀ sH Z z
      ∀ b δ, g b δ = f (zProjection Z b) δ * (ν b : ℂ) ∧
        ∀ c, IsStronglyRegularPoint F K δ →
          IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH (zProjection Z b) δ c →
          ∀ v, IsAuxiliaryValue D' q a₀ d pair s₀ sH Z z b δ c v ↔ v = g b δ

end Langlands.Endoscopy.Cover

import Langlands.Endoscopy.Cover.Descent
import Langlands.Endoscopy.Data.SplittingPairing
import Langlands.Endoscopy.TransferFactor.NormalizationStatements
import Langlands.Endoscopy.EllipticSL2.Auxiliary

/-! # Change of pinning and Whittaker normalization on the two sides of the comparison

Kaletha, *Covers of reductive groups and functoriality*, (4.3.3)–(4.3.4)
and Proposition 4.5.1, with the prime convention of Kottwitz–Shelstad §5.5.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w t r l

section Factors

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- The four-term product evaluated at the given datum. For the prime convention
supply the inverse datum and its choices. There is no division by a discriminant. -/
def pinnedWithoutIV (D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (pair : TorusPairingFamily F K W) (s₀ sH : W → ComplexGL L.n)
    (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : ℂ :=
  choiceDeltaI a₀ d c * choiceDeltaII c * choiceDeltaIIIOne a₀ γG c *
    choiceDeltaIIITwo D' q pair s₀ sH c

/-- New over old for the splitting factor of the datum to which `c` belongs. -/
def pinningRatio (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d d' : GaloisPinningData F K a₀.cover)
    (c : QuasiSplitChoice F K L G H) : ℂˣ :=
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  deltaI F K a d' c.aData c.sT / deltaI F K a d c.aData c.sT

end Factors

/-- For a fixed choice for the inverse datum, identify the multiplier by the
pairing on the preimage torus. Transport comparison across the two splittings
and apply the common root number, both before and after restoring `Δ_IV`. -/
def PinningChangeLaw : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d d' : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (vF : AbsoluteValue F ℝ) (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H),
    IsInverseDatum D D' → IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D' q a₀ d dG dH ℓ pair art jH s₀ sH γH γG c →
    IsQuasiSplitChoice D' q a₀ d' dG dH ℓ pair art jH s₀ sH γH γG c →
    let a := choiceWithTorus a₀ c.inclusion c.isMaximal
    let m := pinningRatio a₀ d d' c
    let R := (deltaIVOf K vF c.inclusion c.inclusionH c.embedding c.point : ℂ)
    let f := fun e => pinnedWithoutIV D' q a₀ e pair s₀ sH γG c
    let g := fun e => deltaZero D' q a₀ e pair s₀ sH vF γG c
    c.dualTorus c.sT = D.s⁻¹ ∧
    (∃ (x y : TorusH1 F K a.scTorus) (κ : fixedDual (torusAction F K a.scTorus)),
      IsSplittingClass F K a d c.aData x ∧ IsSplittingClass F K a d' c.aData y ∧
      κ.val = scRestriction F K a c.sT ∧
      HasTorusValue F K a.scTorus κ (y / x) m ∧
      HasTorusValue F K a.scTorus κ⁻¹ (y / x) m⁻¹) ∧
    (∀ e, g e = f e * R) ∧ f d' = (m : ℂ) * f d ∧ g d' = (m : ℂ) * g d ∧
    ∀ (B : Type l) (A : Type v) (E : Type w) (Z : Type t) (Y : Type r)
      [Group B] [Group A] [Group E] [Group Z] [Group Y]
      (C : GroupExtension A E B) (P : GroupExtension Z Y B)
      (j : Y →* affinePoints H (CommAlgCat.of F F))
      (μ₁ : Pullback C.rightHom P.rightHom →* ℂˣ) (p : Pullback C.rightHom P.rightHom),
      j p.val.2 = γH → ∀ Δx : E → ℂ,
      let z := Δx p.val.1
      let b := (μ₁ p : ℂ)
      (f d = z * b ↔ f d' = ((m : ℂ) * z) * b) ∧
      (g d = z * b * R ↔ g d' = ((m : ℂ) * z) * b * R) ∧
      (f d = z * b → (∀ ε : ℂ, ε * f d = (ε * z) * b) ∧
        ∀ z' : ℂ, f d' = z' * b ↔ z' = (m : ℂ) * z) ∧
      (g d = z * b * R → R ≠ 0 → ∀ z' : ℂ, g d' = z' * b * R ↔ z' = (m : ℂ) * z) ∧
      (g d = z * b * R → ∀ ε : ℂ,
        ε * g d = (ε * z) * b * R ∧
        (∀ Δ, IsWhittakerNormalizedPrime D q a₀ d dG dH ℓ pair art jH s₀ sH vF D' ε Δ →
          Δ (j p.val.2) γG = (ε * z) * b * R) ∧
        ∀ ε' : ℂ, ε' * (m : ℂ) = ε →
          ε' * g d' = ε * g d ∧ ε' * ((m : ℂ) * z) = ε * z)

open EllipticSL2
open scoped MatrixGroups

/-- Simultaneous rescaling of the elliptic pinning and root number, with the
comparison character unchanged on the auxiliary pullback. -/
def EllipticNormalizationLaw : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)] (hl : LocalClasses d)
    (χ ρ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ),
    IsChi d χ → (∀ y, rootParameter χ y * θ (hilbertMap d y) = 1) →
    ∀ (s t b : Fˣ) (L : ℂ) (γG : SL(2, F)) (p : auxiliaryPullback d),
      let m := normWeight d (b : F)
      let f := fun a => (pinnedAuxiliary ρ χ θ s a γG).val p.val.1
      let g := fun a => pinnedRoot a p.val.2 γG
      f (b * t) = m * f t ∧ g (b * t) = m * g t ∧
      (m * L)⁻¹ * f (b * t) = L⁻¹ * f t ∧
      whittakerRoot (m * L) (b * t) p.val.2 γG = whittakerRoot L t p.val.2 γG ∧
      (m * L)⁻¹ * f (b * t) = whittakerRoot L t p.val.2 γG * (auxiliaryMu ρ hl p : ℂ)

/-- Normalization at an individual admissible choice and the elliptic calculation. -/
def FactorNormalizationStatement : Prop :=
  PinningChangeLaw.{u,v,w,t,r,l} ∧ EllipticNormalizationLaw

end Langlands.Endoscopy.Cover

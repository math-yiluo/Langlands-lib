import Langlands.Endoscopy.TransferFactor.WhittakerArtin
import Langlands.Endoscopy.TransferFactor.WeilNormalizationStatements
import Langlands.LocalFactor.DeligneHenniartWitnessAlgebra

/-! # Product of the two corrected Whittaker normalizations -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Whittaker

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem.DeligneHenniart

universe u

/-- Kottwitz–Shelstad (2012), §5.5, ordinary endoscopy. At matching strongly regular
points, `Δ_D^λ Δ'_λ = det V(-1) Δ_IV²` for the common Whittaker normalization. -/
def NormalizedProductStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : PadicField.{u} p) (e : ReciprocityFamily B)
    (ε : NonabelianSystem.Assignment.{u,u} B) (hε : NonabelianSystem.IsSystem B e ε)
    (E : Extension B) (ψ : AdditiveCharacter B E) (μ : SelfDualMeasure B E ψ),
    letI := (fieldData B E).topology
    letI := (fieldData B E).valuativeRel
    letI := (fieldData B E).localField
    let F := E.field
    let W : Type u := weilSubgroup B E
    ∀ (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
      (L : Generic.MatrixLGroup W) (D D' : StandardEndoscopicDatum L)
      (q : W →* (K ≃ₐ[F] K))
      (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
      (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
      [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
      (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
      (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
      (v : AbsoluteValue F ℝ)
      (h : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
      (ΔD Δ' : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ),
      let η : ℂ := epsilon B e ε hε E ψ μ q h.continuous dG dH
      IsWhittakerNormalizedD D q a₀ dsc dG dH ℓ pair art jH s₀ sH v η ΔD →
      IsWhittakerNormalizedPrime D q a₀ dsc dG dH ℓ pair art jH s₀ sH v D' η Δ' →
      ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
        (c c' : QuasiSplitChoice F K L.untwisted G H),
        IsStronglyRegularPoint F K γG →
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
        IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
        ΔD γH γG * Δ' γH γG =
          (fieldDeterminant B e E (virtualClass q h.continuous dG dH) (-1) : ℂ) *
            choiceDeltaIV v c ^ 2

end Langlands.Endoscopy.TransferFactor.Whittaker

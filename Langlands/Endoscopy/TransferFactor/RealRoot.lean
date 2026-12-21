import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.Endoscopy.Real.RealEllipticDiscriminantStatement

/-! # Ordinary root factors for real elliptic tori

The connected calculation in Kaletha–Mezo, Lemma 6.10.2, with the two
root systems evaluated on one torus using the given torus isomorphism.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
namespace Langlands.Endoscopy.TransferFactor

namespace RealRoot

open Langlands.Endoscopy.Real.EllipticDiscriminant

variable {X : Type} [AddCommGroup X]

/-- The real elliptic choices with `a_α = i` on the selected half and
`χ_α = sgn_ℂ⁻¹` on that half. -/
structure IsEllipticChoice (ρ : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) X)
    (R : Finset X) (a : X → ℂˣ) (χ : X → ℂˣ → ℂˣ) : Prop where
  imaginary : ∀ α ∈ R, ρ Complex.conjAe α = -α
  signs : ∀ α ∈ R, (a α : ℂ) = Complex.I ∨ (a α : ℂ) = -Complex.I
  inversePhase : ∀ α ∈ R, (a α : ℂ) = Complex.I → ∀ z : ℂˣ, (χ α z : ℂ) = (phase z)⁻¹

/-- The chosen representatives of the imaginary root pairs. -/
def positive (R : Finset X) (a : X → ℂˣ) : Finset X := by
  classical
  exact R.filter fun α => (a α : ℂ) = Complex.I

/-- The values of the selected roots. -/
def values (R : Finset X) (a : X → ℂˣ) (γ : Multiplicative X →* ℂˣ) :
    ↥(positive R a) → ℂ := fun α => rootValue γ α.val

/-- The product in the two opposite chambers. -/
def pairedProduct {ι : Type} [Fintype ι] (z : ι → ℂ) : ℂ :=
  denominator z * star (denominator z)

/-- Ratio and phase formulas with the elliptic sign convention. -/
def Agrees {ι κ : Type} [Fintype ι] [Fintype κ] (zG : ι → ℂ) (zH : κ → ℂ)
    (dII : ℂ) (dIV : ℝ) : Prop :=
  dII = Real.EllipticDiscriminant.deltaII zG / Real.EllipticDiscriminant.deltaII zH ∧
  (dIV : ℂ) = Real.EllipticDiscriminant.deltaIV (pairedProduct zG) /
    Real.EllipticDiscriminant.deltaIV (pairedProduct zH) ∧
  dII ≠ 0 ∧ 0 < dIV ∧
  (∀ dG dH qG qH : ℕ, 2 * qG = dG + Fintype.card ι → 2 * qH = dH + Fintype.card κ →
    (Complex.I ^ dH / Complex.I ^ dG) * (dII / (dIV : ℂ)) =
      ((-1 : ℂ) ^ qG / (-1 : ℂ) ^ qH) * (denominator zH / denominator zG))

end RealRoot

/-- The real elliptic comparison for an ordinary pair, with roots from `H`
transported by the given isomorphism. -/
def RealRootComparisonStatement : Prop :=
  ∀ {T TH : CommGroupScheme (Spec (CommRingCat.of ℝ))}
    {G H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (i : T.toGrp ⟶ G) (j : TH.toGrp ⟶ H) (f : TH ≅ T),
    IsConnectedReductive G → IsMaximalTorus i →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap ℝ ℂ)).obj T).toGrp →
    IsConnectedReductive H → IsMaximalTorus j →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap ℝ ℂ)).obj TH).toGrp →
    (∀ β ∈ rootSet ℂ j, characterLattice.precompose
      ((CommGroupScheme.baseChange (algebraBaseMap ℝ ℂ)).map f.inv) β ∈ rootSet ℂ i) →
    ∀ (γH : Lie.AffinePoints TH.toGrp ℝ) (a : splitCharacters ℝ ℂ T → ℂˣ)
      (χ : splitCharacters ℝ ℂ T → ℂˣ → ℂˣ),
    let ρ := characterLattice.galoisRepresentation ℝ ℂ T
    let R := rootFinset ℂ i
    let RH := rootFinsetFrom ℂ i j f.hom
    let γ := pointValues ℝ ℂ T (pointImage f.hom γH)
    IsADatum ρ R a → IsChiDatum ρ R χ → RealRoot.IsEllipticChoice ρ R a χ →
    (∀ α ∈ R, rootValue γ α ≠ 1) →
    RealRoot.Agrees (RealRoot.values R a γ) (RealRoot.values RH a γ)
      (deltaIIOf ℂ i j f.hom a χ γH) (deltaIVOf ℂ (AbsoluteValue.abs) i j f.hom γH)

end Langlands.Endoscopy.TransferFactor

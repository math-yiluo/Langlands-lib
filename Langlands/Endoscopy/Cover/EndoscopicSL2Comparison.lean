import Langlands.Endoscopy.Cover.EndoscopicSL2Weil

/-! # The elliptic SL₂ comparison on the pullback over the norm-one torus -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2
open scoped Classical MatrixGroups

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]

/-- The comparison of the two lifts in the splitting by `rootSection`. -/
def invH (hl : LocalClasses d) (p q : rootCover d) : ℂ :=
  (liftSign hl q : ℂ) * (liftSign hl p : ℂ)

/-- Formula (4.3.3) with external lift `p` and internal lift `q` over the same point. -/
def withLift (hl : LocalClasses d) (t : Fˣ) (p q : rootCover d) (δ : SL(2, F)) : ℂ :=
  (pinnedRoot t q δ)⁻¹ * invH hl p q

/-- The genuine character is specified on the kernel and on the split section
by the inverse of the first coordinate of the auxiliary parameter. -/
def IsMu (u : Fˣ) (η : (Extension d)ˣ →* ℂˣ) (μ : auxiliaryPullback d →* ℂˣ) : Prop :=
  (∀ b : Fˣ, (μ (auxiliaryKernel d b) : ℂ) = normWeight d (b : F)) ∧
  ∀ y, μ (auxiliarySection d y) = (inducedTwist d u η (unitLift d u y)).1⁻¹

/-- The classical factor with the LS χ-cochain comparison on the induced torus.
The a-datum is indexed by `s` and the pinning by `t`. -/
def classicalValue (u : Fˣ) (χ η : (Extension d)ˣ →* ℂˣ) (s t : Fˣ)
    (y : (Extension d)ˣ) (δ : SL(2, F)) : ℂ :=
  let z := hilbertMap d y
  if h : Matches z δ then
    (normWeight d (4 * d * ((s : F) * t)))⁻¹ * (deltaII χ s z h.1 : ℂ) *
      (classSign z δ)⁻¹ * (thirdTwo d u χ η y : ℂ)
  else 0

/-- The elliptic calculation of (4.3.1)–(4.3.4), Proposition 4.5.1 and Remark 4.5.2.
`LocalClasses` is the local norm and regular trace-fibre statement. -/
def ComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)] (hl : LocalClasses d),
    (∃ u : Fˣ, u ∉ normSubgroup d) ∧ (∃ χ, IsChi d χ) ∧
    (∀ (t : Fˣ) (p q : rootCover d) (δ : SL(2,F)),
      rootProjection d p = rootProjection d q → withLift hl t p q δ = pinnedRoot t p δ) ∧
    (∀ (t b : Fˣ) (δ : SL(2,F)),
      (fun p : rootCover d => pinnedRoot t p δ) ∈ genuineSpace d ∧
      ∀ p : rootCover d, pinnedRoot (b * t) p δ = normWeight d (b : F) * pinnedRoot t p δ) ∧
    ∀ (u : Fˣ), u ∉ normSubgroup d → ∀ (η : (Extension d)ˣ →* ℂˣ),
      let μ := auxiliaryMu η⁻¹ hl
      (∀ ν, IsMu u η ν ↔ ν = μ) ∧
      (∀ b, μ (auxiliaryCenter d b) = (η (scalarUnits d b))⁻¹) ∧
      ∀ χ, ∀ hχ : IsChi d χ, ∀ (s t : Fˣ) (δ : SL(2,F)),
        let D := fun y => classicalValue u χ η s t y δ
        (D = (pinnedAuxiliary η⁻¹ χ (inverseRestriction χ) s t δ).val) ∧
        (∀ y b, D (y * scalarUnits d b) = D y * ((η (scalarUnits d b))⁻¹ : ℂˣ).val) ∧
        ∀ p : auxiliaryPullback d,
          let y := p.val.1
          let x := p.val.2
          (∀ q : rootCover d, rootProjection d x = rootProjection d q →
              (rootChi hχ q : ℂ) * (thirdTwo d u χ η y : ℂ) * (μ p : ℂ)⁻¹ = invH hl x q) ∧
          D y = pinnedRoot t x δ * (μ p : ℂ) ∧
          (∀ L : ℂ, L⁻¹ * D y = whittakerRoot L t x δ * (μ p : ℂ)) ∧
          ∀ (v : AbsoluteValue F ℝ) (L : ℂ), L ^ 2 = normWeight d (-1) →
            L⁻¹ * D y * rootFactor v δ =
              normWeight d (t : F) * factor v L (hilbertMap d y) δ * ((η y)⁻¹ : ℂˣ).val

end Langlands.Endoscopy.Cover.EndoscopicSL2

import Langlands.Stabilization.Local.Weighted.ScaledRho
import Langlands.Stabilization.Local.Weighted.RationalCharacter

/-! # The correction for a system of functions on centralizers -/

noncomputable section
open Classical Langlands.GMFamily Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

/-- A centralizer root is positive for the parabolic if its restriction is
on a positive rational ray of a restricted root of the parabolic. -/
def centralizerPositive (T S : Finset E) : Finset E :=
  T.filter fun β => restrictedRoot a β ≠ 0 ∧
    ∃ δ ∈ restrictedRoots a S, ∃ q : ℚ, 0 < q ∧ restrictedRoot a β = (q : ℝ) • δ

/-- The product over distinct positive restrictions with coefficients
given by the sum in II.1.9(3). `T` is the root set on `A_{Mη}`. -/
def centralizerProduct (T : Finset E) (ρ : E → E) (b : a → ℝ) (S : Finset E) :
    StrongDual ℝ a → ℂ :=
  correctionFamily a (projectedRho a T ρ) b (centralizerPositive a T S)

/-- The positive rational content of a nonzero character in split coordinates.
This is a choice of scale on each positive rational ray. -/
def characterContent {I : Type} [Fintype I] (m : I → ℚ) : ℚ :=
  ∑ i, |m i|

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]

/-- The family preceding II.1.9(4) at a perturbation `t` in general position. -/
def twistedCorrectionB (T : Finset E) (ρ : E → E) (χ : a → I → ℚ) (t : Torus F I) :
    Finset E → StrongDual ℝ a → ℂ :=
  centralizerProduct a T ρ (fun α => rationalBase F (χ α) t)

/-- Directions off the rational root walls for the centralizer root set `T`. -/
def offRationalWalls (T : Finset E) (χ : a → I → ℚ) : Set (Torus F I) :=
  {t | ∀ α ∈ (restrictedRoots a T).erase 0, rationalBase F (χ α) t ≠ 0}

/-- The comparison of the scaled and ordinary families in II.1.9(4). -/
def twistedComparison (T U : Finset E) (ρ τ : E → E) (χ : a → I → ℚ)
    (t : Torus F I) : Finset E → StrongDual ℝ a → ℂ :=
  twistedCorrectionB a F T ρ χ t / twistedCorrectionB a F U τ χ t

/-- Candidate value at one of the comparison, after cancellation of a
common character on each positive rational ray. -/
def twistedComparisonAtOne (T U : Finset E) (ρ τ : E → E) (χ : a → I → ℚ) :
    Finset E → StrongDual ℝ a → ℂ :=
  let b := fun α => residueNormalizedAbsoluteValue F (characterContent (χ α) : F)
  centralizerProduct a T ρ b / centralizerProduct a U τ b

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.twistedCorrectionB
#check Langlands.Stabilization.Local.Weighted.twistedComparisonAtOne

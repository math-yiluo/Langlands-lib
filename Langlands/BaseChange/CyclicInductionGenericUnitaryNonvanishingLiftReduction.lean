import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement
import Langlands.BaseChange.CyclicInductionParabolicLiftStatement
import Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingStatement
import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.Representation.Classification.LocalFieldUnitaryGenericStatement

/-!
# `κ`-lifts of generic unitary representations with nonvanishing twisted trace

`CyclicInductionGenericUnitaryNonvanishingLiftReductionStatement`: the lift of discrete series
(`CyclicInductionDiscreteSeriesLiftStatement`), the parabolic lift without irreducibility of the
induced representations (`CyclicInductionInducedLiftStatement`), the nonvanishing of induced
`κ`-twisted characters on the regular set (`InducedKappaTwistedCharacterNonvanishingStatement`) and
the exhaustion of generic unitary representations imply
`CyclicInductionGenericUnitaryNonvanishingLiftStatement`. The module proves this implication
(`cyclicInductionGenericUnitaryNonvanishingLift_of_inputs`); the four inputs are premises, not
theorems of this module. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u v uV uW

/-- The lift of discrete series, the parabolic lift without irreducibility of the induced
representations, the nonvanishing of induced twisted characters on the regular set and the
exhaustion of generic unitary representations imply the `κ`-lift of generic unitary
representations with nonvanishing twisted trace. The universe `max v uW` is that of the
square-integrable blocks given by the exhaustion. -/
def CyclicInductionGenericUnitaryNonvanishingLiftReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, max v uW} →
  CyclicInductionInducedLiftStatement.{u, v, uV, max v uW} →
  InducedKappaTwistedCharacterNonvanishingStatement.{u, uV} →
  Classification.LocalFieldUnitaryGenericExhaustionStatement.{v, uW} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u, v, uV, uW}

/-- Write `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}`, lift each `η_a` and twist the lift by `ν^{s_a}`, take
the induced representation with the induced operator, and transport the lift along the
isomorphism; the nonvanishing comes from the irreducible blocks. -/
theorem cyclicInductionGenericUnitaryNonvanishingLift_of_inputs :
    CyclicInductionGenericUnitaryNonvanishingLiftReductionStatement.{u, v, uV, uW} := by
  intro hDS hInd hNV hCL1 F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀
    W _ _ τ hτ hunit hgen
  have : CharZero E := charZero_of_algebra (F := F)
  obtain ⟨B, X, iX, mX, η, s, hη, -, -, ⟨eτ⟩⟩ := hCL1 E m W τ hunit hgen
  choose ef hef0 hefpar using fun n : ℕ => exists_ne_zero_sign_eigenvector hcyc n
  obtain ⟨h, hh⟩ := exists_unit_mul_prod_eq hcyc B (fun a => ef (B.size a)) (fun a => hef0 _)
    (fun a => hefpar _) e₀ he₀ hpar₀
  choose V iV mV π0 hπ0 A0 c0 hP using fun a : Fin B.length =>
    hDS F E σ₀ d (B.size a) hcyc (B.positive a) κ hκ hker b (ef (B.size a)) (hef0 _)
      (hefpar _) (X a) (η a) (hη a).1 (hη a).2
  have hτ2 : ∀ a, IsAdmissible (realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) :=
    fun a => (isAdmissible_twist_iff _ _ (isOpen_ker_realPowerCharacter _
      (isOpen_determinantNorm_ker E _) (s a))).2 (hη a).2.isAdmissible
  have hπ2 : ∀ a, IsAdmissible
      (realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π0 a)) :=
    fun a => (isAdmissible_twist_iff _ _ (isOpen_ker_realPowerCharacter _
      (isOpen_determinantNorm_ker F _) (s a))).2 (hπ0 a)
  have hlift2 := fun a => IsKappaLift.realPowerTwist (hP a).2.2.2 (s a) (hτ2 a) (hπ2 a)
  have hτ2irr : ∀ a, (realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)).IsIrreducible :=
    fun a => (isIrreducible_twist_iff _ _).mpr (hη a).1
  have hπ2irr : ∀ a,
      (realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π0 a)).IsIrreducible :=
    fun a => (isIrreducible_twist_iff _ _).mpr (hP a).1
  have hlift := hInd F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B (fun a => ef (B.size a))
    (fun a => hef0 _) (fun a => hefpar _) h hh X
    (fun a => realPowerTwist (determinantNorm E (B.size a)) (s a) (η a)) hτ2 V
    (fun a => realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π0 a)) hπ2 A0 c0
    hτ2irr hπ2irr hlift2
  exact ⟨_, _, _, _, _, _, _, isKappaLift_of_equiv_left hτ eτ hlift,
    hNV F (m * d) (Nat.mul_pos hm hcyc.pos) (scaledBlockShape B d hcyc.pos) κ hκ V
      (fun a => realPowerTwist (determinantNorm F (B.size a * d)) (s a) (π0 a)) hπ2 A0
      (fun a => (hlift2 a).2.1) hπ2irr⟩

end Langlands.BaseChange

import Langlands.Shimura.Unitary.HarrisBallCentralCharacter
import Langlands.Shimura.Unitary.HarrisBallDualLeviIrreducible
import Langlands.Shimura.Unitary.HarrisBallHilbertProperties

/-! # The ball discrete series attached to a dominant integral weight -/

noncomputable section

open MeasureTheory
open Langlands.Archimedean
open Langlands.Representation.GLHighestWeight
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

variable {m : ℕ} (wt : Fin (m + 2) → ℤ)

/-- The upper-block highest weight for the holomorphic realization. -/
def harrisBallPositiveWeight (j : Fin (m + 1)) : ℤ := wt j.succ - 1

/-- The negative-line weight for the holomorphic realization. -/
def harrisBallNegativeWeight : ℤ := wt 0 + (m : ℤ) + 1

/-- The opposite of the reversed positive-block weight is the highest weight of its dual. -/
def harrisBallDualPositiveWeight (_ : Unit) (j : Fin (m + 1)) : ℤ :=
  -harrisBallPositiveWeight wt j.rev

/-- The principal-minor exponents used in the dual positive-block polynomial. -/
def harrisBallWeightExponents : Fin (m + 1) → ℕ :=
  weightExponents (harrisBallDualPositiveWeight wt) ()

local notation "r" => (m + 1)
local notation "e" => harrisBallWeightExponents wt
local notation "s" => harrisBallPositiveWeight wt 0
local notation "k" => harrisBallNegativeWeight wt
local notation "τ" => ballLeviDualAction e s k

theorem antitone_harrisBallDualPositiveWeight (hwt : Antitone wt) (i : Unit) :
    Antitone (harrisBallDualPositiveWeight wt i) := by
  intro p q hpq
  have hrev : q.rev ≤ p.rev := Fin.rev_le_rev.mpr hpq
  exact neg_le_neg (sub_le_sub_right (hwt (Fin.succ_le_succ_iff.mpr hrev)) 1)

theorem harrisBallWeightExponents_weight (hwt : Antitone wt) (j : Fin r) :
    (hwWeight (fun _ : Unit => e) () j : ℤ) =
      s - harrisBallPositiveWeight wt j.rev := by
  have h := hwWeight_weightExponents (harrisBallDualPositiveWeight wt)
    (antitone_harrisBallDualPositiveWeight wt hwt) () j
  simp only [weightShift, harrisBallDualPositiveWeight, Fin.rev_last] at h
  have hunit : (fun _ : Unit => e) = weightExponents (harrisBallDualPositiveWeight wt) := by
    funext j
    cases j
    rfl
  rw [hunit]
  omega

theorem harrisBallWeightBound (hwt : Antitone wt) : (r : ℤ) + 1 ≤ k - s := by
  have h : wt (0 : Fin (m + 1)).succ ≤ wt 0 := hwt (Fin.zero_le _)
  simp only [harrisBallNegativeWeight, harrisBallPositiveWeight]
  omega

theorem harrisBallScalarExponent (hwt : Antitone wt) :
    ballLeviDualScalarExponent e s k = ∑ j : Fin (m + 2), wt j := by
  rw [ballLeviDualScalarExponent_eq_sum]
  simp only [harrisBallWeightExponents_weight wt hwt, sub_sub_cancel]
  have hrev : (∑ j : Fin r, harrisBallPositiveWeight wt j.rev) =
      ∑ j : Fin r, harrisBallPositiveWeight wt j :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [hrev, Fin.sum_univ_succ wt]
  simp [harrisBallPositiveWeight, harrisBallNegativeWeight, Finset.sum_sub_distrib]
  ring

private instance : Nontrivial (EuclideanSpace ℂ (Fin (hwDim (fun _ : Unit => e)))) := by
  let : Nonempty (Fin (hwDim (fun _ : Unit => e))) := Fin.pos_iff_nonempty.mp (hwDim_pos _)
  infer_instance

variable (hwt : Antitone wt)
variable {I : Type} [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (m + 2) I d
local notation "K" => harrisUnitaryCompact (m + 2) I d
local notation "W" => ballLeviDualSectionWeight e s k (harrisBallWeightBound wt hwt)
local notation "hτ" => isRegular_ballLeviDualAction e s k
local notation "hW" => ballLeviDualSectionWeight_apply e s k (harrisBallWeightBound wt hwt)
local notation "hirr" => isIrreducibleOnStabilizer_ballLeviDualAction e s k

/-- The weighted polynomial Hilbert space for the given dominant integral weight. -/
abbrev HarrisBallDiscreteSeriesSpace : Type := ballPolynomialSpace W

local notation "H" => HarrisBallDiscreteSeriesSpace wt hwt

/-- The holomorphic discrete-series action at the distinguished place. -/
def harrisBallDiscreteSeries :
    HarrisUnitaryGroup (m + 2) I d →* (H →L[ℂ] H) :=
  ballUnitaryPolynomialAction W τ hτ hW (d := d)

local notation "π" => harrisBallDiscreteSeries wt hwt (d := d)

theorem continuous_harrisBallDiscreteSeries [Fintype I] :
    Continuous (fun p : G × H => π p.1 p.2) :=
  continuous_ballUnitaryPolynomialAction W τ hτ hW

theorem inner_harrisBallDiscreteSeries (g : G) (v w : H) :
    ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  inner_ballUnitaryPolynomialAction W τ hτ hW g v w

theorem isTopologicallyIrreducible_harrisBallDiscreteSeries :
    IsTopologicallyIrreducible π :=
  isTopologicallyIrreducible_ballUnitaryPolynomialAction W τ hW hτ hirr

theorem isAdmissible_harrisBallDiscreteSeries : Langlands.Archimedean.IsAdmissible π K :=
  isAdmissible_ballUnitaryPolynomialAction W τ hτ hW hirr

/-- On a scalar at the distinguished place the action has the same exponent as the
finite-dimensional model of the given weight. -/
theorem harrisBallDiscreteSeries_scalar (g : G) (u : ℂˣ)
    (hg : ballUnitaryMatrix r d g = (u : ℂ) • 1) (v : H) :
    π g v = ((u ^ (∑ j : Fin (m + 2), wt j) : ℂˣ) : ℂ) • v := by
  rw [← harrisBallScalarExponent wt hwt]
  exact ballUnitaryPolynomialAction_dualLevi_scalar e s k d (harrisBallWeightBound wt hwt)
    g u hg v

variable [Fintype I] [MeasurableSpace (HarrisUnitaryGroup (m + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (m + 2) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (m + 2) I d)]
  [MeasurableInv (HarrisUnitaryGroup (m + 2) I d)]

/-- All coefficients of the discrete-series action at the distinguished place are
square-integrable. -/
theorem memLp_harrisBallDiscreteSeries_coeff (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (v w : H) : MemLp (fun g : G => ⟪v, π g w⟫_ℂ) 2 μ :=
  memLp_ballUnitaryPolynomial_coeff W τ hτ hW hirr μ v w

end Langlands.Shimura

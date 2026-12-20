import Langlands.Endoscopy.Weighted.RootFactorVariation

/-! # Root arguments after reinstating the type three correction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace RootFactor
variable {E : Type*} [NormedField E] (r : RootFactor E) (ζ b : E)

open scoped Classical in
/-- The remaining argument of a root character after removing the Lie variable.
Here `b` includes the scale of the norm differential. -/
def residualArgument : E :=
  if r.active ζ then
    match r.kind with
    | .ordinary => b / r.a.val
    | .squared => 2 * b / r.a.val
    | .doubled => -b
    | .omitted => 1
  else r.argument ζ

variable [CharZero E]

theorem leading_mul_correction : r.leading ζ b * r.correction = r.χ (r.residualArgument ζ b) := by
  classical
  have hne : (-1 : E) ≠ 1 := by norm_num
  unfold leading correction residualArgument active argument rootDifference
  cases r.kind
  · by_cases h : ζ = 1 <;> simp [h]
  · rw [ite_eq_right (by decide : RestrictedRootCase.squared ≠ .doubled), mul_one]
    apply congrArg (fun z : E => r.χ z)
    by_cases h : ζ = 1
    · subst ζ
      simp [hne]
      ring
    by_cases hm : ζ = -1
    · subst ζ
      simp [hne]
      ring
    simp [h, hm, neg_eq_iff_eq_neg]
    ring
  · rw [ite_eq_left rfl, ← map_mul, div_mul_cancel₀ _ (by norm_num : (2 : E) ≠ 0)]
    by_cases h : ζ = -1
    · simp [h]
    simp [h, neg_eq_iff_eq_neg, sub_eq_add_neg, add_comm]
  · simp

theorem residualArgument_ne_zero (d : Eˣ) : r.residualArgument ζ d ≠ 0 := by
  intro h
  have hz := r.leading_mul_correction ζ d
  rw [h, map_zero] at hz
  exact mul_ne_zero (r.leading_ne_zero ζ d) r.correction_ne_zero hz

omit [CharZero E] in
/-- The ordinary and squared active terms admit cancellation even for a
ramified character. The doubled term has no ambient denominator. -/
theorem residual_of_active (h : r.active ζ) :
    r.residualArgument ζ b = match r.kind with
      | .ordinary => b / r.a.val
      | .squared => 2 * b / r.a.val
      | .doubled => -b
      | .omitted => 1 := by
  rw [residualArgument, ite_eq_left h]

theorem residual_at_one : r.residualArgument 1 b = match r.kind with
    | .ordinary => b / r.a.val
    | .squared => 2 * b / r.a.val
    | .doubled => 2
    | .omitted => 1 := by
  have hne : (1 : E) ≠ -1 := by norm_num
  unfold residualArgument active argument
  cases r.kind <;> simp [hne, one_add_one_eq_two]

theorem residual_at_neg_one : r.residualArgument (-1) b = match r.kind with
    | .ordinary => -2 / r.a.val
    | .squared => 2 * b / r.a.val
    | .doubled => -b
    | .omitted => 1 := by
  have hne : (-1 : E) ≠ 1 := by norm_num
  unfold residualArgument active argument
  cases r.kind <;> simp [hne, show (-1 : E) - 1 = -2 by ring]

/-- Being unramified for the norm topology on the root field. -/
def trivialOnUnits : Prop := ∀ u : E, ‖u‖ = 1 → r.χ u = 1

variable {p : ℕ} [Fact p.Prime] [IsUltrametricDist E]

theorem residual_unramified (hu : r.trivialOnUnits) (hp : ‖(p : E)‖ < 1) (ho : 2 < p)
    (hζ : PrimeToRoot p ζ) (ha : ‖(r.a : E)‖ = 1) (hb : ‖b‖ = 1) :
    r.χ (r.residualArgument ζ b) = 1 := by
  have ht : ‖(2 : E)‖ = 1 := by
    simpa using norm_natCast_eq_one_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  rw [← leading_mul_correction, r.leading_eq_one hu hp ho hζ ha hb, one_mul]
  unfold correction
  split
  · exact hu _ ht
  · rfl

end RootFactor

variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, NormedField (K i)]
  [∀ i, CharZero (K i)] (r : ∀ i, RootFactor (K i)) (s : ∀ i, K i) (b : ∀ i, (K i)ˣ)

theorem rootConstant_mul_correction :
    (rootConstant r s b : ℂ) * typeThreeCorrection r =
      ∏ i, (r i).χ ((r i).residualArgument (s i) (b i)) := by
  change (∏ i, (r i).leading (s i) (b i)) * (∏ i, (r i).correction) = _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (r i).leading_mul_correction _ _

open scoped Classical in
/-- Indices where the character can detect integral units. -/
def ramifiedRootIndices : Finset ι := Finset.univ.filter fun i => ¬(r i).trivialOnUnits

variable {p : ℕ} [Fact p.Prime] [∀ i, IsUltrametricDist (K i)]

theorem rootConstant_ramified (hp : ∀ i, ‖(p : K i)‖ < 1) (ho : 2 < p)
    (hs : ∀ i, PrimeToRoot p (s i))
    (hu : ∀ i, (r i).trivialOnUnits → ‖((r i).a : K i)‖ = 1 ∧ ‖(b i : K i)‖ = 1) :
    (rootConstant r s b : ℂ) * typeThreeCorrection r =
      ∏ i ∈ ramifiedRootIndices r, (r i).χ ((r i).residualArgument (s i) (b i)) := by
  classical
  rw [rootConstant_mul_correction]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have ht : (r i).trivialOnUnits := by simpa [ramifiedRootIndices] using hi
  exact (r i).residual_unramified _ _ ht (hp i) ho (hs i) (hu i ht).1 (hu i ht).2

end Langlands.Endoscopy.Weighted

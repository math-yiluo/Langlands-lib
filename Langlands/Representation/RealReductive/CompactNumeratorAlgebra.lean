import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.LinearCombination

/-! # Finite formal characters and a quadratic differential operator -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.FormalCharacter
open AddMonoidAlgebra

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
local notation "A" => AddMonoidAlgebra ℂ W

/-- The unshifted product of denominator factors. -/
def denom (s : Finset W) : A := ∏ α ∈ s, (1 - single (-α) 1)

/-- A character counted with one monomial per basis vector. -/
def charSum {I : Type*} [Fintype I] (w : I → W) : A := ∑ i, single (w i) 1

/-- Coefficientwise multiplication by a real symbol. -/
def diag (p : W → ℝ) : A →ₗ[ℂ] A where
  toFun f := ofCoeff (Finsupp.onFinset f.coeff.support (fun μ => (p μ : ℂ) * f.coeff μ)
    (fun μ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)))
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

omit [AddCommGroup W] [Module ℝ W] in
@[simp] theorem coeff_diag (p : W → ℝ) (f : A) (μ : W) :
    (diag p f).coeff μ = (p μ : ℂ) * f.coeff μ := rfl

omit [AddCommGroup W] [Module ℝ W] in
@[simp] theorem diag_single (p : W → ℝ) (μ : W) (c : ℂ) :
    diag p (single μ c) = single μ ((p μ : ℂ) * c) := by
  classical
  ext ν
  by_cases h : μ = ν <;> simp [h]

variable (P : LinearMap.BilinForm ℝ W)

/-- Directional differentiation with the pairing `P`. -/
def diff (μ : W) := diag (P μ)

/-- The quadratic operator with shift `r`. -/
def lap (r : W) := diag (fun μ => P (μ + r) (μ + r) - P r r)

theorem diff_mul (μ : W) (f g : A) :
    diff P μ (f * g) = diff P μ f * g + f * diff P μ g := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add, hf, hg, map_add, add_mul, add_mul]; ring
  | single a x =>
    induction g using induction_linear with
    | zero => simp
    | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add, mul_add]; ring
    | single b y =>
      simp only [diff, single_mul_single, diag_single, map_add, Complex.ofReal_add, ← single_add]
      congr 1
      ring

variable {I : Type*} [Fintype I] (w : I → W)

private def cross (f : A) : A := ∑ i, diff P (w i) f * single (w i) 1

private theorem cross_mul (f g : A) : cross P w (f * g) = cross P w f * g + f * cross P w g := by
  unfold cross
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff_mul]
  ring

private theorem cross_factor (hs : P.IsSymm) (α : W) :
    cross P w (1 - single (-α) 1) = single (-α) 1 * diff P α (charSum w) := by
  unfold cross charSum
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, show diff P (w i) 1 = 0 by
    rw [one_def, diff, diag_single]; simp, zero_sub]
  simp only [diff, diag_single, map_neg, Complex.ofReal_neg, mul_one, hs.eq (w i) α,
    single_mul_single, one_mul, ← single_neg, neg_neg]

private theorem cross_denom (hs : P.IsSymm) (s : Finset W) (U : W → A)
    (hu : ∀ α ∈ s, (1 - single (-α) 1) * U α =
      (1 + single (-α) 1) * diff P α (charSum w)) :
    2 * cross P w (denom s) = denom s * ∑ α ∈ s, (U α - diff P α (charSum w)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he (μ : W) : diff P μ 1 = 0 := by rw [one_def, diff, diag_single]; simp
    simp [denom, cross, he]
  | @insert α s ha ih =>
    have h := hu α (Finset.mem_insert_self _ _)
    have he : (1 - single (-α) 1) * (U α - diff P α (charSum w)) =
        2 * (single (-α) 1 * diff P α (charSum w)) := by rw [mul_sub, h]; ring
    rw [show denom (insert α s) = (1 - single (-α) 1) * denom s from Finset.prod_insert ha,
      cross_mul, cross_factor P w hs, Finset.sum_insert ha, mul_add, ← mul_assoc, ← he, mul_left_comm (2 : A) (1 - single (-α) 1),
      ih (fun β hb => hu β (Finset.mem_insert_of_mem hb))]
    ring

private theorem lap_mul_single (hs : P.IsSymm) (r : W) (f : A) (μ : W) :
    lap P r (f * single μ 1) = lap P r f * single μ 1 + f * lap P r (single μ 1) +
      2 * (diff P μ f * single μ 1) := by
  ext ν
  simp only [lap, diff, diag_single, two_mul, coeff_add, Finsupp.add_apply,
    coeff_mul_single_apply, coeff_diag, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, hs.eq ν μ, hs.eq r μ, hs.eq r ν]
  push_cast
  ring

private theorem lap_eq (hs : P.IsSymm) {s : Finset W} {r : W} (hr : ∑ α ∈ s, α = 2 • r) (f : A) :
    lap P r f = diag (fun μ => P μ μ) f + ∑ α ∈ s, diff P α f := by
  ext ν
  simp only [lap, diff, coeff_add, Finsupp.add_apply, coeff_sum, Finsupp.finsetSum_apply,
    coeff_diag, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [← LinearMap.sum_apply, ← map_sum, hr, two_nsmul]
  simp only [map_add, LinearMap.add_apply, hs.eq ν r]
  push_cast
  ring

/-- The trace recursion for each pair of opposite roots makes the numerator an eigenvector
of the shifted quadratic operator, provided the denominator is killed by that operator. -/
theorem lap_mul_charSum (hs : P.IsSymm) {s : Finset W} {r : W} (hr : ∑ α ∈ s, α = 2 • r)
    (hd : lap P r (denom s) = 0) (U : W → A)
    (hu : ∀ α ∈ s, (1 - single (-α) 1) * U α =
      (1 + single (-α) 1) * diff P α (charSum w))
    (c : ℂ) (hc : diag (fun μ => P μ μ) (charSum w) + ∑ α ∈ s, U α = c • charSum w) :
    lap P r (denom s * charSum w) = c • (denom s * charSum w) := by
  have h : lap P r (denom s * charSum w) = denom s * lap P r (charSum w) +
      2 * cross P w (denom s) := by
    simp only [charSum, Finset.mul_sum, map_sum, lap_mul_single P hs, hd, zero_mul, zero_add,
      Finset.sum_add_distrib, cross]
  rw [h, lap_eq P hs hr, cross_denom P w hs s U hu, Finset.sum_sub_distrib, ← mul_add,
    add_assoc, add_sub_cancel, hc, mul_smul_comm]

section Support
omit [Module ℝ W]

private theorem coeff_insert [DecidableEq W] (s : Finset W) (f : A) (μ α : W) (ha : α ∉ s) :
    (denom (insert α s) * f).coeff μ =
      (denom s * f).coeff μ - (denom s * f).coeff (α + μ) := by
  rw [denom, Finset.prod_insert ha, mul_assoc, sub_mul, one_mul, coeff_sub,
    Finsupp.sub_apply, coeff_single_mul_apply, neg_neg, one_mul]
  rfl

/-- Multiplication by the denominator preserves any additive subgroup of exponents
containing the roots. -/
theorem support_subgroup (s : Finset W) (f : A) (H : AddSubgroup W)
    (hs : ∀ α ∈ s, α ∈ H) (hf : ∀ μ, f.coeff μ ≠ 0 → μ ∈ H)
    (μ : W) (hm : (denom s * f).coeff μ ≠ 0) : μ ∈ H := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty => exact hf μ (by simpa [denom] using hm)
  | @insert α s ha ih =>
    have ih' := ih (fun β hb => hs β (Finset.mem_insert_of_mem hb))
    rw [coeff_insert s f μ α ha] at hm
    by_cases h : (denom s * f).coeff μ = 0
    · have h' := ih' (α + μ) (by simpa [h] using hm)
      simpa using H.sub_mem h' (hs α (Finset.mem_insert_self _ _))
    · exact ih' μ h

/-- At or above a supporting hyperplane for a functional positive on the roots,
the denominator does not change the coefficient. -/
theorem coeff_of_upper (s : Finset W) (f : A) (p : W →+ ℝ) (hp : ∀ α ∈ s, 0 < p α)
    (μ : W) (h : ∀ ν, f.coeff ν ≠ 0 → p ν ≤ p μ) :
    (denom s * f).coeff μ = f.coeff μ := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty => simp [denom]
  | @insert α s ha ih =>
    have ih' := ih (fun β hb => hp β (Finset.mem_insert_of_mem hb))
    have hlt : p μ < p (α + μ) := by rw [map_add]; exact lt_add_of_pos_left _ (hp α (by simp))
    have hz : f.coeff (α + μ) = 0 := by_contra fun hn => hlt.not_ge (h _ hn)
    rw [coeff_insert s f μ α ha, ih' μ h, ih' (α + μ) (fun ν hn => (h ν hn).trans hlt.le),
      hz, sub_zero]

/-- A reflection that permutes the other positive roots negates the shifted coefficients. -/
theorem coeff_reflect [DecidableEq W] (s : Finset W) (f : A) (e : W ≃+ W) (α : W)
    (ha : α ∈ s) (he : e α = -α) (hs : ∀ β ∈ s.erase α, e β ∈ s.erase α)
    (hf : mapDomainRingEquiv ℂ e f = f) (μ : W) :
    (denom s * f).coeff (e μ - α) = -(denom s * f).coeff μ := by
  let E := mapDomainRingEquiv ℂ e
  have hperm : E (denom (s.erase α)) = denom (s.erase α) := by
    rw [denom, map_prod]
    have hbij : (s.erase α).image e = s.erase α :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hs)
        (Finset.card_image_of_injective _ e.injective).ge
    conv_rhs => rw [← hbij, Finset.prod_image e.injective.injOn]
    exact Finset.prod_congr rfl fun β _ => by simp [E]
  have heq : E (denom s * f) = -(single α 1 * (denom s * f)) := by
    have hd : denom s = (1 - single (-α) 1) * denom (s.erase α) :=
      (Finset.mul_prod_erase _ _ ha).symm
    have hmul : (single α 1 : A) * single (-α) 1 = 1 := by rw [single_mul_single, add_neg_cancel, one_mul, one_def]
    rw [hd, map_mul, map_mul, hperm, show E f = f from hf, map_sub, map_one,
      show E (single (-α) 1) = single α 1 by simp [E, he], ← mul_assoc, ← mul_assoc,
      mul_sub, mul_one, hmul, neg_mul_eq_neg_mul, neg_mul_eq_neg_mul, neg_sub]
  have hcoeff := congrArg (fun g : A => g.coeff (e μ)) heq
  have hleft : (E (denom s * f)).coeff (e μ) = (denom s * f).coeff μ := by
    unfold E
    rw [coeff_mapDomainRingEquiv]
    simp [Finsupp.equivMapDomain_apply]
  change (E (denom s * f)).coeff (e μ) = _ at hcoeff
  rw [hleft] at hcoeff
  simpa [coeff_single_mul_apply, sub_eq_add_neg, add_comm] using congrArg Neg.neg hcoeff.symm

end Support
end Langlands.RealReductive.FormalCharacter

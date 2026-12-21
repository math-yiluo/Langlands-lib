import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A uniform valuation bound from the Nullstellensatz -/

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

open ValuativeRel MvPolynomial
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] {ι : Type v}

private theorem upper (a b : F) : ∃ c : F, a ≤ᵥ c ∧ b ≤ᵥ c := by
  rcases vle_total a b with h | h
  · exact ⟨b, h, vle_rfl⟩
  · exact ⟨a, vle_rfl, h⟩

/-- On integral arguments, a polynomial is bounded by a constant from the
ground field, independently of the valued extension. -/
theorem integral_polynomial_bound (p : MvPolynomial ι F) :
    ∃ c : F, 1 ≤ᵥ c ∧ ∀ (K : Type u) [Field K] [ValuativeRel K] [Algebra F K]
      [ValuativeExtension F K] (x : ι → K), (∀ i, x i ≤ᵥ 1) →
        aeval x p ≤ᵥ algebraMap F K c := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, ha⟩ := upper 1 a
    refine ⟨c, hc, ?_⟩
    intro K _ _ _ _ x _
    rw [aeval_C]
    exact (ValuativeExtension.vle_iff_vle _ _).mpr ha
  | add p q hp hq =>
    obtain ⟨a, ha, hp⟩ := hp
    obtain ⟨b, _, hq⟩ := hq
    obtain ⟨c, ac, bc⟩ := upper a b
    refine ⟨c, vle_trans ha ac, ?_⟩
    intro K _ _ _ _ x hx
    rw [map_add]
    exact vle_add (vle_trans (hp K x hx) ((ValuativeExtension.vle_iff_vle _ _).mpr ac))
      (vle_trans (hq K x hx) ((ValuativeExtension.vle_iff_vle _ _).mpr bc))
  | mul_X p i hp =>
    obtain ⟨c, hc, hp⟩ := hp
    refine ⟨c, hc, ?_⟩
    intro K _ _ _ _ x hx
    rw [map_mul, aeval_X]
    simpa only [mul_one] using mul_vle_mul (hp K x hx) (hx i)

/-- A linear estimate for the value of a member of the ideal in terms of
the values of all generators on the integral polydisc. -/
def IdealEstimate (S : Set (MvPolynomial ι F)) (p : MvPolynomial ι F) : Prop :=
  ∃ c : F, 1 ≤ᵥ c ∧ ∀ (K : Type u) [Field K] [ValuativeRel K] [Algebra F K]
    [ValuativeExtension F K] (x : ι → K), (∀ i, x i ≤ᵥ 1) →
      ∀ b : K, 0 <ᵥ b → (∀ q ∈ S, aeval x q <ᵥ b) →
        aeval x p <ᵥ algebraMap F K c * b

theorem idealEstimate_of_mem {S : Set (MvPolynomial ι F)} {p : MvPolynomial ι F}
    (hp : p ∈ Ideal.span S) : IdealEstimate S p := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    refine ⟨1, vle_rfl, ?_⟩
    intro K _ _ _ _ x _ b _ hs
    simpa only [map_one, one_mul] using hs p h
  | zero =>
    refine ⟨1, vle_rfl, ?_⟩
    intro K _ _ _ _ x _ b hb _
    simpa only [map_zero, map_one, one_mul] using hb
  | add p q _ _ hp hq =>
    obtain ⟨a, ha, hp⟩ := hp
    obtain ⟨d, _, hq⟩ := hq
    obtain ⟨c, ac, dc⟩ := upper a d
    refine ⟨c, vle_trans ha ac, ?_⟩
    intro K _ _ _ _ x hx b hb hs
    rw [map_add]
    rcases vle_add_cases (aeval x p) (aeval x q) with h | h
    · exact h.trans_vlt ((hp K x hx b hb hs).trans_vle
        (mul_vle_mul_left ((ValuativeExtension.vle_iff_vle _ _).mpr ac) b))
    · exact h.trans_vlt ((hq K x hx b hb hs).trans_vle
        (mul_vle_mul_left ((ValuativeExtension.vle_iff_vle _ _).mpr dc) b))
  | smul p q _ hq =>
    obtain ⟨a, ha, hp⟩ := integral_polynomial_bound p
    obtain ⟨d, hd, hq⟩ := hq
    refine ⟨a * d, by simpa only [one_mul] using mul_vle_mul ha hd, ?_⟩
    intro K _ _ _ _ x hx b hb hs
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    have ha' : 0 <ᵥ algebraMap F K a :=
      zero_vlt_iff.mpr ((map_ne_zero _).mpr (zero_vlt_one.trans_vle ha).ne_zero)
    exact (mul_vle_mul_left (hp K x hx) _).trans_vlt
      ((mul_vlt_mul_iff_right ha').mpr (hq K x hx b hb hs))

/-- A system with no geometric zero cannot vanish to arbitrarily high
precision on integral tuples, even when the valued extension varies. -/
theorem uniform_nullstellensatz [Finite ι] (S : Set (MvPolynomial ι F))
    (h : ∀ x : ι → AlgebraicClosure F, (∀ p ∈ S, aeval x p = 0) → False) :
    ∃ a : F, a ≠ 0 ∧ a ≤ᵥ 1 ∧
      ∀ (K : Type u) [Field K] [ValuativeRel K] [Algebra F K] [ValuativeExtension F K]
        (x : ι → K), (∀ i, x i ≤ᵥ 1) → (∀ p ∈ S, aeval x p <ᵥ algebraMap F K a) → False := by
  have he : zeroLocus (AlgebraicClosure F) (Ideal.span S) = ∅ := by
    rw [zeroLocus_span]
    exact Set.eq_empty_of_forall_notMem h
  have ho : (1 : MvPolynomial ι F) ∈ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F), he,
      vanishingIdeal_empty]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := ho
  rw [one_pow] at hn
  obtain ⟨c, hc, hbound⟩ := idealEstimate_of_mem hn
  have hc' := (zero_vlt_one.trans_vle hc).ne_zero
  refine ⟨c⁻¹, inv_ne_zero hc', (inv_vle_one hc').mpr hc, ?_⟩
  intro K _ _ _ _ x hx hs
  have hpos : 0 <ᵥ algebraMap F K c⁻¹ := zero_vlt_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero hc'))
  have ht := hbound K x hx _ hpos hs
  rw [map_one, ← map_mul, mul_inv_cancel₀ hc', map_one] at ht
  exact ht.not_vle vle_rfl

end Langlands.Endoscopy.Weighted.CommutingPerturbation

import Langlands.Analysis.FaceExponentialPolynomialTail
import Langlands.Representation.RealReductive.FaceExpansionRayLimit

/-! # Polynomial growth of normalized face values on a nonpositive ray -/

set_option autoImplicit false

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- On an open face ray where all active normalized exponents have nonpositive
real part, the normalized coefficient is eventually bounded by a polynomial. -/
def FaceRayPolynomialGrowthStatement : Prop :=
  ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E.IsFaceExpansion f →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
      (∀ ν ∈ E.exponents, (ν H).re ≤ 0) →
      ∀ a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
          ‖normalizedFaceValue f a H t‖ ≤ C * (1 + |t|) ^ E.degreeBound

set_option maxHeartbeats 600000 in
theorem faceRayPolynomialGrowth : FaceRayPolynomialGrowthStatement (P := P) := by
  intro E f hE H hH hle a
  let d := E.degreeBound
  let q (ν : E.exponents) := E.rayPolynomial ν.val a H
  let term (ν : P.ComplexDual) (t : ℝ) :=
    (E.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))
  obtain ⟨r, _, hr⟩ := hE a.1 a.2.1 a.2.2
  have hray : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P.positiveRoots, r < α (t • H) :=
    P.positiveRoots_finite.eventually_all.mpr fun α hα =>
      (eventually_gt_atTop (r / α H)).mono fun t ht => by
        simpa only [map_smul, smul_eq_mul] using (div_lt_iff₀ (hH α hα)).mp ht
  obtain ⟨T, hT⟩ := eventually_atTop.mp hray
  have hseries (t : ℝ) (ht : T ≤ t) :
      Summable (fun ν : E.exponents => ‖term ν.val t‖) ∧
        (∑' ν : E.exponents, term ν.val t) = normalizedFaceValue f a H t := by
    obtain ⟨ha, hs⟩ := hr (t • H) (hT t ht)
    have hterm (ν : P.ComplexDual) :
        Complex.exp (↑(P.rho H * t) : ℂ) * E.term ν a (t • H) = term ν t := by
      dsimp only [term]
      rw [CoefficientExpansion.term, eval_rayPolynomial, mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
    have ha' (ν : P.ComplexDual) :
        ‖term ν t‖ = ‖Complex.exp (↑(P.rho H * t) : ℂ)‖ * ‖E.term ν a (t • H)‖ := by
      rw [← hterm, norm_mul]
    have hsum : HasSum (fun ν => term ν t) (normalizedFaceValue f a H t) := by
      simp_rw [← hterm, normalizedFaceValue]
      exact hs.mul_left _
    have hsupport : Function.support (fun ν => term ν t) ⊆ E.exponents := by
      intro ν hν
      by_contra hn
      exact hν (by simp [term, E.rayPolynomial_eq_zero_of_notMem_exponents hn])
    refine ⟨?_, (tsum_subtype_eq_of_support_subset hsupport).trans hsum.tsum_eq⟩
    simp_rw [ha']
    exact (ha.mul_left _).subtype _
  let z (ν : E.exponents) := ν.val H - 1
  have hShift (ν : E.exponents) (t : ℝ) :
      ‖(q ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ))‖ =
        ‖term ν.val t‖ * Real.exp (-t) := by
    have he : z ν * (t : ℂ) = ν.val H * (t : ℂ) + -(t : ℂ) := by
      dsimp only [z]
      ring
    rw [he, Complex.exp_add, ← mul_assoc, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re]
  have hz (ν : E.exponents) : (z ν).re ≤ -(1 : ℝ) := by
    have h := sub_le_sub_right (hle ν.val ν.property) 1
    simpa only [z, Complex.sub_re, Complex.one_re, zero_sub] using h
  obtain ⟨C, hC, hbound⟩ := Langlands.Analysis.exponentialPolynomialTailBound q z d T 1
    zero_lt_one (fun ν => E.natDegree_rayPolynomial_le ν.val a H) hz (fun k => by
      simp_rw [hShift]
      exact ((hseries (T + (k.val : ℝ)) (by simp)).1.mul_right _))
  refine ⟨C * Real.exp (T + d), mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  filter_upwards [eventually_ge_atTop (T + (d : ℝ))] with t ht
  obtain ⟨ha, hs⟩ := hseries t (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hb := (hbound t ht).2
  simp_rw [hShift] at hb
  rw [tsum_mul_right] at hb
  calc
    ‖normalizedFaceValue f a H t‖ ≤ ∑' ν : E.exponents, ‖term ν.val t‖ := by
      rw [← hs]
      exact norm_tsum_le_tsum_norm ha
    _ = ((∑' ν : E.exponents, ‖term ν.val t‖) * Real.exp (-t)) * Real.exp t := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (C * ((1 + |t|) ^ d * Real.exp (-1 * (t - (T + d))))) * Real.exp t :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = (C * Real.exp (T + d)) * (1 + |t|) ^ E.degreeBound := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add]
      rw [show -1 * (t - (T + d)) + t = T + d by ring]
      unfold d
      ring

end Langlands.RealReductive.CoefficientExpansion

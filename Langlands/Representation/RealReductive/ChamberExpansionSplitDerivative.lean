import Langlands.Representation.RealReductive.RegroupedFaceSplitDerivative
import Langlands.Representation.RealReductive.ChamberExpansionDifferentiability
import Langlands.Representation.RealReductive.ChamberExpansionVanishingProof
import Langlands.Representation.RealReductive.HilbertNilradicalVanishing
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Differentiating a full chamber expansion in a split direction -/

noncomputable section

set_option autoImplicit false
open Filter

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

section Polynomials
open MvPolynomial
variable {σ : Type*} [Fintype σ]

/-- Directional derivative in polynomial coordinates. -/
def directional (y : σ → ℂ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ i, y i • pderiv i p

theorem directional_coeff_zero (y : σ → ℂ) (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ)
    (hm : p.totalDegree ≤ m.sum (fun _ n => n)) :
    (directional y p).coeff m = 0 := by
  classical
  rw [directional, coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_smul, coeff_pderiv]
  have hz : p.coeff (m + Finsupp.single i 1) = 0 := by
    by_contra hn
    have h := (le_totalDegree (mem_support_iff.mpr hn)).trans hm
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h
    omega
  rw [hz, zero_mul, smul_zero]

theorem directional_degree_le (y : σ → ℂ) (p : MvPolynomial σ ℂ) :
    (directional y p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  exact le_of_not_ge fun h => mem_support_iff.mp hm (directional_coeff_zero y p m h)

private theorem eval_directional (x y : σ → ℂ) (p : MvPolynomial σ ℂ) :
    (Polynomial.derivative (MvPolynomial.eval₂Hom Polynomial.C (fun i =>
      Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p)).eval 0 =
        MvPolynomial.eval x (directional y p) := by
  classical
  let e := MvPolynomial.eval₂Hom Polynomial.C (fun i =>
    Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
  have he (q : MvPolynomial σ ℂ) : (e q).eval 0 = MvPolynomial.eval x q := by
    change Polynomial.evalRingHom 0 (MvPolynomial.eval₂Hom Polynomial.C _ q) = _
    rw [MvPolynomial.map_eval₂Hom]
    have h : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ :=
      RingHom.ext fun _ => Polynomial.eval_C
    simp only [h, Polynomial.coe_evalRingHom, map_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, add_zero]
    rfl
  change (Polynomial.derivative (e p)).eval 0 = _
  induction p using MvPolynomial.induction_on with
  | C c => simp [directional, e]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, hp, hq, ← map_add]
    simp [directional, smul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hd : directional y (p * X i) = directional y p * X i + y i • p := by
      simp only [directional, pderiv_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
        smul_mul_assoc]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [pderiv_X_of_ne hj.symm]
      · simp
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, he, he, hd]
    rw [smul_eq_C_mul]
    simp only [e, eval₂Hom_X', Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
      Polynomial.eval_C, map_add, map_mul, eval_C, eval_X]
    ring

end Polynomials

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- The formal differentiated expansion, with the half-sum of roots included. -/
def splitDerivative {A : Type x} (E : CoefficientExpansion P A) (Y : P.splitPart) :
    CoefficientExpansion P A where
  polynomial ν a := directional (fun i => ((Module.finBasis ℝ P.splitPart).repr Y i : ℂ))
    (E.polynomial ν a) + (ν Y - (P.rho Y : ℂ)) • E.polynomial ν a
  degreeBound := E.degreeBound
  totalDegree_le ν a := (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((directional_degree_le _ _).trans (E.totalDegree_le ν a))
    ((MvPolynomial.totalDegree_smul_le _ _).trans (E.totalDegree_le ν a)))

variable {E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)} {f : G → ℂ}

open _root_.Polynomial in
private theorem splitDerivative_term (ν : P.ComplexDual) (k : R.maximalCompact × R.maximalCompact)
    (T Y : P.splitPart) :
    let p := C (Complex.exp (ν T - (P.rho T : ℂ))) * E.affineRayPolynomial ν k T Y
    (E.splitDerivative Y).term ν k T = p.derivative.eval 0 +
      (ν Y - (P.rho Y : ℂ)) * p.eval 0 := by
  intro p
  have he := eval_directional (fun i => ((Module.finBasis ℝ P.splitPart).repr T i : ℂ))
    (fun i => ((Module.finBasis ℝ P.splitPart).repr Y i : ℂ)) (E.polynomial ν k)
  change (E.affineRayPolynomial ν k T Y).derivative.eval 0 = _ at he
  have h0 : (E.affineRayPolynomial ν k T Y).eval 0 = E.coefficient ν k T := by
    simpa using E.eval_affineRayPolynomial ν k T Y 0
  simp only [p, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C, he, h0]
  simp only [term, coefficient, splitDerivative, MvPolynomial.smul_eq_C_mul, map_add, map_mul,
    MvPolynomial.eval_C]
  ring

open _root_.Polynomial in
/-- Termwise differentiation in an arbitrary split direction at an interior point. -/
theorem hasSum_splitDerivative (hch : E.IsChamberExpansion f) (hfin : E.HasFiniteLeadingExponents)
    (k : R.maximalCompact × R.maximalCompact) (T Y : P.splitPart) (hT : T ∈ P.openPositiveChamber)
    {w : ℂ} (hd : HasDerivAt (fun t : ℝ =>
      f ((k.1 : G) * (P.splitPartExp (T + t • Y) : G) * (k.2 : G))) w 0) :
    HasSum (fun ν => (E.splitDerivative Y).term ν k T) w := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let s := {t : ℝ | T + t • Y ∈ P.openPositiveChamber}
  have hs : IsOpen s := P.isOpen_openPositiveChamber.preimage
    (show Continuous (fun t : ℝ => T + t • Y) by fun_prop)
  have h0 : (0 : ℝ) ∈ s := by simpa [s] using hT
  let p (ν : E.exponents) := C (Complex.exp (ν.val T - (P.rho T : ℂ))) *
    E.affineRayPolynomial ν.val k T Y
  let z (ν : E.exponents) := ν.val Y - (P.rho Y : ℂ)
  have hp (ν : E.exponents) : (p ν).natDegree ≤ E.degreeBound :=
    (natDegree_C_mul_le _ _).trans (E.natDegree_affineRayPolynomial_le _ _ _ _)
  obtain ⟨B, hB, hB'⟩ := exists_imaginaryBound_of_restrictExponents (E' := E) hfin
    LinearMap.id (fun η hη => ⟨η, hη, fun _ => rfl⟩) Y
  have hz (ν : E.exponents) : |(z ν).im| ≤ B := by
    simpa only [z, Complex.sub_im, Complex.ofReal_im, sub_zero] using hB' ν.val ν.property
  have heval (t : ℝ) (ν : E.exponents) : (p ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ)) =
      E.term ν.val k (T + t • Y) := by
    simp only [p, z, eval_mul, eval_C, eval_affineRayPolynomial, term]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [map_add, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  have hsum (t : ℝ) (ht : t ∈ s) :
      Summable fun ν : E.exponents => ‖(p ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ))‖ := by
    simp only [heval]
    exact (hch _ ht k).1.subtype E.exponents
  obtain ⟨w', hw', hd'⟩ := Langlands.Analysis.polynomialExponentialLineDerivative
    E.exponents p z E.degreeBound B hp hB hz s hs hsum 0 h0
  have hw : w = w' := by
    apply hd.unique
    apply hd'.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds h0] with t ht
    simp only [heval]
    have hsupp : Function.support (fun ν => E.term ν k (T + t • Y)) ⊆ E.exponents := by
      intro ν hν
      exact ⟨k, T + t • Y, fun hz => hν (by simp [term, hz])⟩
    exact ((hasSum_subtype_iff_of_support_subset hsupp).2 (hch _ ht k).2).tsum_eq.symm
  rw [hw]
  have hsupp : Function.support (fun ν => (E.splitDerivative Y).term ν k T) ⊆ E.exponents := by
    intro ν hν
    apply NilradicalVanishing.mem_exponents_of_polynomial_ne_zero (a := k)
    intro hz
    exact hν (by simp [term, coefficient, splitDerivative, hz, directional])
  apply (hasSum_subtype_iff_of_support_subset hsupp).mp
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, p, z,
    Function.comp_def, splitDerivative_term] using hw'

end Langlands.RealReductive.CoefficientExpansion

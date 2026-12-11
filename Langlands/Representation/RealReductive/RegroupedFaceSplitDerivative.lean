import Langlands.Analysis.PolynomialExponentialLineDerivative
import Langlands.Representation.RealReductive.RegroupedFaceRayCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Split derivatives of regrouped face coefficients -/

noncomputable section

open Filter Polynomial
open scoped BigOperators ContDiff Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

private theorem contDiffOn_polynomialExponentialSeries {ι : Type u}
    (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (B : ℝ)
    (hp : ∀ i, (p i).natDegree ≤ d) (hB : 0 ≤ B) (hz : ∀ i, |(z i).im| ≤ B)
    (s : Set ℝ) (hs : IsOpen s)
    (habs : ∀ t ∈ s, Summable fun i => ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) :
    ContDiffOn ℝ ∞ (fun t : ℝ => ∑' i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing p with
  | zero =>
    apply contDiffOn_zero.mpr
    intro t ht
    obtain ⟨_, _, h⟩ := Langlands.Analysis.polynomialExponentialLineDerivative
      ι p z d B hp hB hz s hs habs t ht
    exact h.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    let q (i : ι) := (p i).derivative + C (z i) * p i
    have hq (i : ι) : (q i).natDegree ≤ d := by
      simpa only [max_self] using
        natDegree_add_le_of_le ((natDegree_derivative_le (p i)).trans
          ((Nat.sub_le _ _).trans (hp i)))
          ((natDegree_C_mul_le (z i) (p i)).trans (hp i))
    have hdiff (t : ℝ) (ht : t ∈ s) :=
      Langlands.Analysis.polynomialExponentialLineDerivative ι p z d B hp hB hz s hs habs t ht
    have hqabs (t : ℝ) (ht : t ∈ s) :
        Summable fun i => ‖(q i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖ := by
      obtain ⟨_, h, _⟩ := hdiff t ht
      simp only [q, eval_add, eval_mul, eval_C]
      exact h.summable.norm
    refine ⟨fun t ht => ?_, by simp, (ih q hq hqabs).congr fun t ht => ?_⟩
    · obtain ⟨_, _, h⟩ := hdiff t ht
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨_, hsum, hder⟩ := hdiff t ht
      simpa only [q, eval_add, eval_mul, eval_C, hder.deriv] using hsum.tsum_eq.symm

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R} {A : Type x}

private def interpolationNode (d : ℕ) (j : Fin (d + 1)) : ℂ :=
  ((j.val : ℝ) : ℂ)

/-- In the face-ray polynomial at `T + s • Y`, the coefficient of degree `n`
is itself a polynomial in `s`. -/
def affineRayCoefficientPolynomial (E : CoefficientExpansion P A) (ν : P.ComplexDual)
    (a : A) (T Y H : P.splitPart) (n : ℕ) : ℂ[X] :=
  ∑ j : Fin (E.degreeBound + 1),
    C ((Lagrange.basis Finset.univ (interpolationNode E.degreeBound) j).coeff n) *
      E.affineRayPolynomial ν a (T + (j.val : ℝ) • H) Y

theorem natDegree_affineRayCoefficientPolynomial_le (E : CoefficientExpansion P A)
    (ν : P.ComplexDual) (a : A) (T Y H : P.splitPart) (n : ℕ) :
    (E.affineRayCoefficientPolynomial ν a T Y H n).natDegree ≤ E.degreeBound := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (E.natDegree_affineRayPolynomial_le _ _ _ _)

theorem eval_affineRayCoefficientPolynomial (E : CoefficientExpansion P A)
    (ν : P.ComplexDual) (a : A) (T Y H : P.splitPart) (n : ℕ) (s : ℝ) :
    (E.affineRayCoefficientPolynomial ν a T Y H n).eval (s : ℂ) =
      (E.affineRayPolynomial ν a (T + s • Y) H).coeff n := by
  let d := E.degreeBound
  let p := E.affineRayPolynomial ν a (T + s • Y) H
  have hinj : Function.Injective (interpolationNode d) := by
    intro j k hjk
    apply Fin.ext
    have hcast : (j.val : ℝ) = k.val := Complex.ofReal_injective hjk
    exact_mod_cast hcast
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    simpa using
      (natDegree_le_iff_degree_le.mp (E.natDegree_affineRayPolynomial_le ν a (T + s • Y) H))
        |>.trans_lt (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) from by
          exact_mod_cast d.lt_succ_self)
  have hinterp := congrArg (fun q : ℂ[X] => q.coeff n)
    (Lagrange.eq_interpolate hinj.injOn hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hinterp
  rw [hinterp]
  simp only [affineRayCoefficientPolynomial, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  dsimp only [p, interpolationNode, d]
  rw [E.eval_affineRayPolynomial, E.eval_affineRayPolynomial, add_right_comm]

private theorem affineRayPolynomial_eq_zero_of_notMem_exponents
    (E : CoefficientExpansion P A) {ν : P.ComplexDual} (hν : ν ∉ E.exponents)
    (a : A) (T H : P.splitPart) :
    E.affineRayPolynomial ν a T H = 0 := by
  have hrange := Set.infinite_range_of_injective Complex.ofReal_injective
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hrange.mono ?_)
  rintro _ ⟨t, rfl⟩
  change (E.affineRayPolynomial ν a T H).eval (t : ℂ) = 0
  rw [E.eval_affineRayPolynomial]
  by_contra hn
  exact hν ⟨a, T + t • H, hn⟩

/-- On an open split line in the zero Levi, differentiating a regrouped face
coefficient differentiates the polynomial-exponential terms in its active
restriction fiber. -/
def RegroupedFaceSplitDerivativeStatement : Prop :=
  ∀ (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents → E.IsRegrouping h E₀ →
    ∀ (H : P.splitPart) (T Y : P₀.splitPart),
      P₀.rho (h.inclusion H) = P.rho H →
      ∀ (k₁ k₂ : R.maximalCompact) (m : ℝ → P.zeroLeviSubgroup) (s : Set ℝ), IsOpen s →
        (∀ t ∈ s, P.splitProj ((T + t • Y : P₀.splitPart) : 𝔸) = 0 ∧
          (m t : G) = (P₀.splitPartExp (T + t • Y) : G) ∧
          (∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + (T + t • Y) ∈ P₀.openPositiveChamber)) →
        ∀ (μ : P.ComplexDual) (n : ℕ),
          let fiber := {ν : P₀.ComplexDual // h.restrictExponent ν = μ}
          let active : Set fiber := {ν | ν.val ∈ E₀.exponents}
          let p (ν : active) :=
            C (Complex.exp (ν.val.val T - (P₀.rho T : ℂ))) *
              E₀.affineRayCoefficientPolynomial ν.val.val (k₁, k₂) T Y (h.inclusion H) n
          let z (ν : active) := ν.val.val Y - (P₀.rho Y : ℂ)
          let c (r : ℝ) := (E.affineRayPolynomial μ (k₁, m r, k₂) 0 H).coeff n
          ContDiffOn ℝ ∞ c s ∧ ∀ t ∈ s, ∃ w : ℂ,
            HasSum (fun ν : active => ((p ν).derivative.eval (t : ℂ) +
              z ν * (p ν).eval (t : ℂ)) * Complex.exp (z ν * (t : ℂ))) w ∧ HasDerivAt c w t

theorem regroupedFaceSplitDerivative :
    RegroupedFaceSplitDerivativeStatement (P₀ := P₀) (P := P) := by
  classical
  intro h E₀ E f hch hfin hreg H T Y hρ k₁ k₂ m s hs hline μ n fiber active p z c
  let l := hfin.1.toFinset
  let b (ν : P₀.ComplexDual) := |(ν Y).im|
  have hb : ∀ ν : active, |(z ν).im| ≤ ∑ η ∈ l, b η := by
    intro ν
    obtain ⟨η, hη, α, _, heq⟩ := hfin.2 ν.val.val ν.property
    have hvalue : ν.val.val Y = η Y - (α Y : ℂ) :=
      congrArg (fun ξ : P₀.ComplexDual => ξ Y) heq
    have him : (z ν).im = (η Y).im := by
      simp [z, hvalue, Complex.sub_im]
    rw [him]
    exact Finset.single_le_sum (f := b) (fun ξ _ => abs_nonneg ((ξ Y).im))
      (hfin.1.mem_toFinset.mpr hη)
  let a (r : ℝ) (ν : fiber) := Complex.exp (ν.val (T + r • Y) - (P₀.rho (T + r • Y) : ℂ)) *
    (E₀.affineRayPolynomial ν.val (k₁, k₂) (T + r • Y) (h.inclusion H)).coeff n
  have ha (r : ℝ) (hr : r ∈ s) :
      (Summable fun ν : fiber => ‖a r ν‖) ∧
        HasSum (a r) ((E.affineRayPolynomial μ (k₁, m r, k₂) 0 H).coeff n) := by
    obtain ⟨hproj, hm, hopen⟩ := hline r hr
    exact regroupedFaceRayCoefficients h E₀ E f hch hreg H (T + r • Y) hρ hproj hopen k₁ k₂
      (m r) hm μ n
  have haeval (r : ℝ) (ν : active) :
      (p ν).eval (r : ℂ) * Complex.exp (z ν * (r : ℂ)) = a r ν.val := by
    simp only [p, z, a, eval_mul, eval_C, eval_affineRayCoefficientPolynomial]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    simp only [map_add, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  have hsupp (r : ℝ) : Function.support (a r) ⊆ active := by
    intro ν hν
    by_contra hν'
    have hzero := E₀.affineRayPolynomial_eq_zero_of_notMem_exponents
      hν' (k₁, k₂) (T + r • Y) (h.inclusion H)
    apply hν
    simp [a, hzero]
  have hp (ν : active) : (p ν).natDegree ≤ E₀.degreeBound :=
    (natDegree_C_mul_le _ _).trans (E₀.natDegree_affineRayCoefficientPolynomial_le _ _ _ _ _ _)
  have hB : 0 ≤ ∑ η ∈ l, b η := Finset.sum_nonneg fun η _ => abs_nonneg ((η Y).im)
  let F (r : ℝ) := ∑' ν : active, (p ν).eval (r : ℂ) * Complex.exp (z ν * (r : ℂ))
  have hsum (r : ℝ) (hr : r ∈ s) :
      Summable fun ν : active => ‖(p ν).eval (r : ℂ) * Complex.exp (z ν * (r : ℂ))‖ := by
    simp only [haeval]
    exact (ha r hr).1.subtype active
  have hEq : Set.EqOn c F s := by
    intro r hr
    simp only [F, haeval]
    exact ((hasSum_subtype_iff_of_support_subset (hsupp r)).2 (ha r hr).2).tsum_eq.symm
  refine ⟨(contDiffOn_polynomialExponentialSeries p z _ _ hp hB hb s hs hsum).congr hEq, ?_⟩
  intro t ht
  obtain ⟨w, hw, hder⟩ := Langlands.Analysis.polynomialExponentialLineDerivative
    active p z E₀.degreeBound _ hp hB hb s hs hsum t ht
  exact ⟨w, hw, hder.congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds ht) hEq)⟩

end Langlands.RealReductive.CoefficientExpansion

import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial coefficients of a regrouped face expansion -/

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

private theorem hasSum_coeff_of_eventually_hasSum_eval {ι : Type x}
    (p : ι → ℂ[X]) (q : ℂ[X]) (d : ℕ) (hp : ∀ i, (p i).natDegree ≤ d)
    (hq : q.natDegree ≤ d) (heval : ∀ᶠ t : ℝ in atTop,
      (Summable fun i => ‖(p i).eval (t : ℂ)‖) ∧
      HasSum (fun i => (p i).eval (t : ℂ)) (q.eval (t : ℂ))) (n : ℕ) :
    (Summable fun i => ‖(p i).coeff n‖) ∧ HasSum (fun i => (p i).coeff n) (q.coeff n) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp heval
  let node (k : Fin (d + 1)) : ℝ := T + k.val
  let z (k : Fin (d + 1)) : ℂ := node k
  let b (k : Fin (d + 1)) := (Lagrange.basis Finset.univ z k).coeff n
  have hz : Function.Injective z := by
    intro j k hjk
    apply Fin.ext
    have he : node j = node k := Complex.ofReal_injective hjk
    have hcast : (j.val : ℝ) = k.val := add_left_cancel he
    exact_mod_cast hcast
  have hnode (k : Fin (d + 1)) : T ≤ node k := by simp [node]
  have hinterp (r : ℂ[X]) (hr : r.natDegree ≤ d) :
      r.coeff n = ∑ k, r.eval (z k) * b k := by
    have hdeg : r.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      simpa using (natDegree_le_iff_degree_le.mp hr).trans_lt
        (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) from by exact_mod_cast d.lt_succ_self)
    have h := congrArg (fun r : ℂ[X] => r.coeff n) (Lagrange.eq_interpolate hz.injOn hdeg)
    simpa only [b, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] using h
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      (summable_sum (s := Finset.univ) fun k _ => ((hT _ (hnode k)).1).mul_right ‖b k‖)
    rw [hinterp _ (hp i)]
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun k => (p i).eval (z k) * b k)
  · simp_rw [hinterp _ (hp _), hinterp q hq]
    exact hasSum_sum fun k _ => ((hT _ (hnode k)).2).mul_right (b k)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

variable {A : Type x}

/-- The polynomial obtained by evaluating a split coefficient along `T + t • H`. -/
def affineRayPolynomial (E : CoefficientExpansion P A) (ν : P.ComplexDual)
    (a : A) (T H : P.splitPart) : ℂ[X] :=
  let c (U : P.splitPart) (i : Fin (Module.finrank ℝ P.splitPart)) : ℂ :=
    (Module.finBasis ℝ P.splitPart).repr U i
  MvPolynomial.eval₂Hom C (fun i => C (c T i) + C (c H i) * Polynomial.X) (E.polynomial ν a)

theorem natDegree_affineRayPolynomial_le (E : CoefficientExpansion P A) (ν : P.ComplexDual)
    (a : A) (T H : P.splitPart) :
    (E.affineRayPolynomial ν a T H).natDegree ≤ E.degreeBound := by
  unfold affineRayPolynomial
  change ((E.polynomial ν a).eval₂ C _).natDegree ≤ E.degreeBound
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((MvPolynomial.le_totalDegree hm).trans (E.totalDegree_le ν a))
  calc
    _ ≤ m i * 1 := by
      apply natDegree_pow_le_of_le
      rw [natDegree_C_add]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = _ := Nat.mul_one _

theorem eval_affineRayPolynomial (E : CoefficientExpansion P A) (ν : P.ComplexDual)
    (a : A) (T H : P.splitPart) (t : ℝ) :
    (E.affineRayPolynomial ν a T H).eval (t : ℂ) = E.coefficient ν a (T + t • H) := by
  unfold affineRayPolynomial coefficient
  change Polynomial.evalRingHom (t : ℂ) (MvPolynomial.eval₂Hom C _ (E.polynomial ν a)) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hconst : (Polynomial.evalRingHom (t : ℂ)).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun _ => eval_C
  simp only [hconst, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_X,
    map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  exact congrArg (fun c => MvPolynomial.eval c (E.polynomial ν a))
    (funext fun i => by ring)

/-- A coefficient of a polynomial on the face is the absolutely convergent sum of
the corresponding weighted affine-ray coefficients in its restriction fiber. -/
def RegroupedFaceRayCoefficientsStatement : Prop :=
  ∀ (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E.IsRegrouping h E₀ →
    ∀ (H : P.splitPart) (T : P₀.splitPart),
      P₀.rho (h.inclusion H) = P.rho H → P.splitProj (T : 𝔸) = 0 →
      (∀ᶠ t : ℝ in atTop, h.inclusion (t • H) + T ∈ P₀.openPositiveChamber) →
      ∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
        (m : G) = (P₀.splitPartExp T : G) →
        ∀ (μ : P.ComplexDual) (n : ℕ),
          let a (ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ}) :=
            Complex.exp (ν.val T - (P₀.rho T : ℂ)) *
              (E₀.affineRayPolynomial ν.val (k₁, k₂) T (h.inclusion H)).coeff n
          (Summable fun ν => ‖a ν‖) ∧
            HasSum a ((E.affineRayPolynomial μ (k₁, m, k₂) 0 H).coeff n)

theorem regroupedFaceRayCoefficients : RegroupedFaceRayCoefficientsStatement (P₀ := P₀) (P := P) :=
  by
  intro h E₀ E f hE₀ hE H T hρ hT hopen k₁ k₂ m hm μ n a
  let fiber := {ν : P₀.ComplexDual // h.restrictExponent ν = μ}
  let p (ν : fiber) := C (Complex.exp (ν.val T - (P₀.rho T : ℂ))) *
    E₀.affineRayPolynomial ν.val (k₁, k₂) T (h.inclusion H)
  let q := E.affineRayPolynomial μ (k₁, m, k₂) 0 H
  let d := max E₀.degreeBound E.degreeBound
  have hs : ∀ᶠ t : ℝ in atTop,
      (Summable fun ν => ‖(p ν).eval (t : ℂ)‖) ∧
      HasSum (fun ν => (p ν).eval (t : ℂ)) (q.eval (t : ℂ)) := by
    filter_upwards [hopen] with t ht
    let c := Complex.exp ((μ H - (P.rho H : ℂ)) * (t : ℂ))
    have hc : c ≠ 0 := Complex.exp_ne_zero _
    have htag (ν : fiber) :
        c * (p ν).eval (t : ℂ) = E₀.term ν.val (k₁, k₂) (h.inclusion (t • H) + T) := by
      have hν : ν.val (h.inclusion H) = μ H := LinearMap.congr_fun ν.property H
      simp only [p, eval_mul, eval_C, eval_affineRayPolynomial, map_smul h.inclusion,
        add_comm T (t • h.inclusion H), c]
      rw [← mul_assoc, ← Complex.exp_add, mul_comm, term]
      congr 2
      simp only [map_add, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
        Complex.ofReal_mul, hν, hρ]
      ring
    have htagQ : c * q.eval (t : ℂ) = E.term μ (k₁, m, k₂) (t • H) := by
      dsimp only [q, c]
      rw [eval_affineRayPolynomial, zero_add, mul_comm, term]
      congr 2
      simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
    have hp (ν : fiber) : (p ν).eval (t : ℂ) =
        c⁻¹ * E₀.term ν.val (k₁, k₂) (h.inclusion (t • H) + T) := by
      rw [← htag ν, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hq : q.eval (t : ℂ) = c⁻¹ * E.term μ (k₁, m, k₂) (t • H) := by
      rw [← htagQ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    constructor
    · simp_rw [hp, norm_mul]
      exact ((hE₀ _ ht (k₁, k₂)).1.subtype _).mul_left ‖c⁻¹‖
    · simp_rw [hp, hq]
      exact (hE.2 _ _ hT ht _ _ _ hm μ).mul_left _
  have hp (ν : fiber) : (p ν).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans ((E₀.natDegree_affineRayPolynomial_le _ _ _ _).trans
      (le_max_left _ _))
  have hq : q.natDegree ≤ d :=
    (E.natDegree_affineRayPolynomial_le _ _ _ _).trans (le_max_right _ _)
  simpa only [a, p, coeff_C_mul] using hasSum_coeff_of_eventually_hasSum_eval p q d hp hq hs n

end Langlands.RealReductive.CoefficientExpansion

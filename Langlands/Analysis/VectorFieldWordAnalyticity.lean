import Langlands.Analysis.VectorFieldWordCoefficients
import Langlands.Analysis.ScalarEllipticAnalyticityProof
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Analyticity of solutions of polynomial equations in a square-sum word operator -/

noncomputable section

open scoped ContDiff Topology
open Set Filter

set_option autoImplicit false

namespace Langlands.Analysis

variable {d n : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

/-- The derivative of an analytic function along an analytic vector field is analytic. -/
theorem analyticOnNhd_fderiv_apply_field {f : F → ℂ} {V : F → F} {S : Set F}
    (hf : AnalyticOnNhd ℝ f S) (hV : AnalyticOnNhd ℝ V S) :
    AnalyticOnNhd ℝ (fun x => fderiv ℝ f x (V x)) S := by
  have hf' : AnalyticOnNhd ℝ (fderiv ℝ f) S := hf.fderiv
  intro x hx
  exact ((ContinuousLinearMap.id ℝ (F →L[ℝ] ℂ)).analyticAt_bilinear
    (fderiv ℝ f x, V x)).comp₂ (hf' x hx) (hV x hx)

/-- The word coefficients are analytic where the vector fields are analytic. -/
theorem analyticOnNhd_vectorFieldWordCoeff {V : Fin n → F → F} {S : Set F}
    (hV : ∀ i, AnalyticOnNhd ℝ (V i) S) :
    ∀ (w : List (Fin n)) (k : ℕ) (W : Fin k → Fin d),
      AnalyticOnNhd ℝ (vectorFieldWordCoeff V w k W) S
  | [], 0, _ => analyticOnNhd_const
  | [], _ + 1, _ => analyticOnNhd_const
  | i :: w, 0, W =>
      analyticOnNhd_fderiv_apply_field (analyticOnNhd_vectorFieldWordCoeff hV w 0 W) (hV i)
  | i :: w, k + 1, W => by
      have h1 := analyticOnNhd_fderiv_apply_field
        (analyticOnNhd_vectorFieldWordCoeff hV w (k + 1) W) (hV i)
      have h2 := analyticOnNhd_vectorFieldWordCoeff hV w k (Fin.tail W)
      have h3 : AnalyticOnNhd ℝ (fun x => (((V i x) (W 0) : ℝ) : ℂ)) S := fun x hx =>
        (Complex.ofRealCLM.analyticAt _).comp
          (((EuclideanSpace.proj (W 0) : F →L[ℝ] ℝ).analyticAt _).comp (hV i x hx))
      exact h1.add (h3.mul h2)

/-- The word repeating every letter of a tuple twice: `squareWord i = [i 0, i 0, i 1, i 1, …]`.
It encodes the summand `X_{i 0}² ⋯ X_{i (j-1)}²` of the `j`-th power of a sum of squares. -/
def squareWord {j : ℕ} (i : Fin j → Fin n) : List (Fin n) :=
  (List.ofFn i).flatMap fun a => [a, a]

theorem length_squareWord {j : ℕ} (i : Fin j → Fin n) : (squareWord i).length = 2 * j := by
  simp [squareWord, List.length_flatMap, List.sum_ofFn, mul_comm]

theorem prod_map_squareWord {M : Type*} [CommMonoid M] (f : Fin n → M) :
    ∀ {j : ℕ} (i : Fin j → Fin n), ((squareWord i).map f).prod = ∏ a : Fin j, f (i a) ^ 2
  | 0, i => by simp [squareWord]
  | j + 1, i => by
      have ih := prod_map_squareWord f (fun a : Fin j => i a.succ)
      simp only [squareWord, List.ofFn_succ, List.flatMap_cons, List.map_append,
        List.prod_append] at ih ⊢
      rw [ih, Fin.prod_univ_succ]
      simp [pow_two, mul_assoc]

/-- In a semiring, `(∑_a B_a B_a)^j` is the sum over all `i : Fin j → Fin n` of the ordered
products `B_{i_0} B_{i_0} ⋯ B_{i_{j-1}} B_{i_{j-1}}` along `squareWord i`. -/
theorem sum_mul_self_pow_eq_sum_squareWord {R : Type*} [Semiring R] (B : Fin n → R) :
    ∀ j : ℕ, (∑ a, B a * B a) ^ j = ∑ i : Fin j → Fin n, ((squareWord i).map B).prod
  | 0 => by simp [squareWord]
  | j + 1 => by
      rw [pow_succ', sum_mul_self_pow_eq_sum_squareWord B j, Finset.sum_mul_sum,
        ← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      simp [squareWord, List.ofFn_succ, Fin.consEquiv, mul_assoc]

/-- The top-order symbol identity for a word of prescribed length. -/
private theorem vectorFieldWordCoeff_symbol_of_length
    (V : Fin n → F → F) (x : F) (ξ : F →L[ℝ] ℝ) (w : List (Fin n)) (k : ℕ) (hw : w.length = k) :
    ∑ W : Fin k → Fin d, vectorFieldWordCoeff V w k W x * ∏ j : Fin k, ((ξ (e (W j)) : ℝ) : ℂ) =
      (w.map fun a => ((ξ (V a x) : ℝ) : ℂ)).prod := by
  subst hw
  exact vectorFieldWordCoeff_symbol V x ξ w

/-- **Analyticity for polynomials in a sum of squares.** Let `V` be analytic vector fields on an
open set `S` spanning the tangent space at every point (no nonzero covector kills all of them),
and let `G w` be the iterated directional derivatives `G (i :: w) = ∂_{V i} (G w)` of a smooth
function `G []`. If `∑ j ≤ m, c j (∑ᵢ ∂_{V i}²)ʲ` with `c m ≠ 0` annihilates `G []` on `S`, then
`G []` is real analytic on `S`. -/
theorem analyticOnNhd_of_squareSum_polynomial {N : ℕ} {V : Fin N → F → F} {S : Set F}
    (hS : IsOpen S) (hV : ∀ i, AnalyticOnNhd ℝ (V i) S)
    (hspan : ∀ x ∈ S, ∀ ξ : F →L[ℝ] ℝ, ξ ≠ 0 → ∃ i, ξ (V i x) ≠ 0)
    (G : List (Fin N) → F → ℂ) (hG0 : ContDiffOn ℝ ∞ (G []) S)
    (hGs : ∀ i w, ∀ x ∈ S, G (i :: w) x = fderiv ℝ (G w) x (V i x))
    (m : ℕ) (c : ℕ → ℂ) (hc : c m ≠ 0)
    (hann : ∀ x ∈ S, ∑ j ∈ Finset.range (m + 1),
      c j * ∑ i : Fin j → Fin N, G (squareWord i) x = 0) :
    AnalyticOnNhd ℝ (G []) S := by
  have hVs : ∀ i, ContDiffOn ℝ ∞ (V i) S := fun i =>
    AnalyticOnNhd.contDiffOn_of_completeSpace (hV i)
  let D : CoordinateScalarOperator F d (2 * m) :=
    { basis := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      coefficient := fun k W x => ∑ j ∈ Finset.range (m + 1),
        c j * ∑ i : Fin j → Fin N, vectorFieldWordCoeff V (squareWord i) k.val W x }
  have hcoef : D.AnalyticCoefficientsOn S := by
    intro k W
    show AnalyticOnNhd ℝ (fun x => ∑ j ∈ Finset.range (m + 1),
        c j * ∑ i : Fin j → Fin N, vectorFieldWordCoeff V (squareWord i) k.val W x) S
    refine Finset.analyticOnNhd_fun_sum (𝕜 := ℝ) _ fun j _ => ?_
    exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ =>
      analyticOnNhd_vectorFieldWordCoeff hV _ _ _)
  have hexp : ∀ j (i : Fin j → Fin N), j ≤ m → ∀ x ∈ S,
      G (squareWord i) x = ∑ k ∈ Finset.range (2 * m + 1), ∑ W : Fin k → Fin d,
        vectorFieldWordCoeff V (squareWord i) k W x *
          iteratedFDeriv ℝ k (G []) x (fun q => e (W q)) := by
    intro j i hj x hx
    exact vectorFieldWord_expansion hS hVs hG0 G (fun _ _ => rfl) hGs (squareWord i) (2 * m)
      (by rw [length_squareWord]; omega) x hx
  have hact : ∀ x ∈ S, D.action (G []) x = 0 := by
    intro x hx
    rw [← hann x hx]
    simp only [CoordinateScalarOperator.action, D, OrthonormalBasis.coe_toBasis]
    rw [Fin.sum_univ_eq_sum_range (fun k => ∑ W : Fin k → Fin d,
      (∑ j ∈ Finset.range (m + 1), c j * ∑ i : Fin j → Fin N,
        vectorFieldWordCoeff V (squareWord i) k W x) *
          iteratedFDeriv ℝ k (G []) x (fun q => e (W q))) (2 * m + 1)]
    symm
    calc ∑ j ∈ Finset.range (m + 1), c j * ∑ i : Fin j → Fin N, G (squareWord i) x
        = ∑ j ∈ Finset.range (m + 1), c j * ∑ i : Fin j → Fin N,
            ∑ k ∈ Finset.range (2 * m + 1), ∑ W : Fin k → Fin d,
              vectorFieldWordCoeff V (squareWord i) k W x *
                iteratedFDeriv ℝ k (G []) x (fun q => e (W q)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          exact hexp j i (by simpa [Nat.lt_succ_iff] using hj) x hx
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          have h1 : ∀ j ∈ Finset.range (m + 1), (∑ i : Fin j → Fin N,
              ∑ k ∈ Finset.range (2 * m + 1), ∑ W : Fin k → Fin d,
                c j * (vectorFieldWordCoeff V (squareWord i) k W x *
                  iteratedFDeriv ℝ k (G []) x (fun q => e (W q)))) =
              ∑ k ∈ Finset.range (2 * m + 1), ∑ W : Fin k → Fin d, ∑ i : Fin j → Fin N,
                c j * vectorFieldWordCoeff V (squareWord i) k W x *
                  iteratedFDeriv ℝ k (G []) x (fun q => e (W q)) := by
            intro j _
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            simp only [mul_assoc]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
  have hell : D.IsEllipticOn S := by
    intro x hx ξ hξ
    have hlow : ∀ j < m, ∀ (i : Fin j → Fin N) (W : Fin (2 * m) → Fin d),
        vectorFieldWordCoeff V (squareWord i) (2 * m) W = 0 :=
      fun j hj i W => vectorFieldWordCoeff_eq_zero V _ _ W (by rw [length_squareWord]; omega)
    have htop : ∀ i : Fin m → Fin N, ∑ W : Fin (2 * m) → Fin d,
        vectorFieldWordCoeff V (squareWord i) (2 * m) W x *
          ∏ q : Fin (2 * m), ((ξ (e (W q)) : ℝ) : ℂ) =
          ∏ a : Fin m, ((ξ (V (i a) x) : ℝ) : ℂ) ^ 2 := by
      intro i
      rw [vectorFieldWordCoeff_symbol_of_length V x ξ (squareWord i) (2 * m) (length_squareWord i),
        prod_map_squareWord]
    have hsymb : D.principalSymbol x ξ = c m * (∑ a : Fin N, ((ξ (V a x) : ℝ) : ℂ) ^ 2) ^ m := by
      have h1 : D.principalSymbol x ξ = ∑ j ∈ Finset.range (m + 1), c j * ∑ i : Fin j → Fin N,
          ∑ W : Fin (2 * m) → Fin d, vectorFieldWordCoeff V (squareWord i) (2 * m) W x *
            ∏ q : Fin (2 * m), ((ξ (e (W q)) : ℝ) : ℂ) := by
        simp only [CoordinateScalarOperator.principalSymbol, D, OrthonormalBasis.coe_toBasis,
          Fin.val_last, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_comm
      rw [h1, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · rw [Finset.sum_congr rfl fun i _ => htop i, Finset.sum_pow', Fintype.piFinset_univ]
      · intro j hj
        rw [Finset.sum_eq_zero, mul_zero]
        intro i _
        refine Finset.sum_eq_zero fun W _ => ?_
        rw [hlow j (Finset.mem_range.1 hj) i W, Pi.zero_apply, zero_mul]
    rw [hsymb]
    obtain ⟨a, ha⟩ := hspan x hx ξ hξ
    have hpos : 0 < ∑ b : Fin N, (ξ (V b x)) ^ 2 :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha)))
        (Finset.single_le_sum (fun b _ => sq_nonneg (ξ (V b x))) (Finset.mem_univ a))
    have hcast : (∑ b : Fin N, ((ξ (V b x) : ℝ) : ℂ) ^ 2) =
        ((∑ b : Fin N, (ξ (V b x)) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast]
    exact mul_ne_zero hc (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hpos.ne'))
  exact scalarEllipticAnalyticity F d (2 * m) D S (G []) hS hcoef hell hG0 hact

end Langlands.Analysis

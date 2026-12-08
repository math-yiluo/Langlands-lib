import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Batteries.Tactic.OpenPrivate

/-! # Eigenvalue gaps for the real Harris Cartans -/

noncomputable section

open Langlands.BaseChange Langlands.GeneralLinear
open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

open private compactPhasePairs from Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel

private theorem product_offDiag_snd {n : ℕ} (a : Fin n → ℝ) :
    (∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a p.2) = (∏ i, a i) ^ (n - 1) := by
  have h := Finset.prod_finset_product_right' (Finset.univ : Finset (Fin n)).offDiag
    (Finset.univ : Finset (Fin n)) (fun j => Finset.univ.erase j) (fun p => by simp)
    (f := fun _ j => a j)
  rw [h, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- For a diagonal of determinant modulus one, the square root of the
absolute discriminant is the product of the unordered eigenvalue gaps. -/
def HarrisDiagonalWeylEigenvalueGapsStatement : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℂˣ), (∏ i, ‖(u i : ℂ)‖) = 1 →
    Real.sqrt ‖weylDiscriminant (Iwasawa.diagonalUnits u)‖ =
      harrisCompactPhaseGapProduct (fun i => (u i : ℂ))

theorem harrisDiagonalWeylEigenvalueGaps : HarrisDiagonalWeylEigenvalueGapsStatement := by
  intro n u hu
  let S := (Finset.univ : Finset (Fin n)).offDiag
  let L := compactPhasePairs n
  let U := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1
  let a (p : Fin n × Fin n) := ‖(u p.1 : ℂ) - (u p.2 : ℂ)‖
  have hpart : S = L ∪ U := by
    ext p
    simp [S, L, U, compactPhasePairs]
  have hdis : Disjoint L U := Finset.disjoint_left.mpr fun p hp hq =>
    (show p.1 < p.2 by simpa [L, compactPhasePairs] using hp).asymm (by simpa [U] using hq)
  have hswap : (∏ p ∈ U, a p) = ∏ p ∈ L, a p := by
    refine Finset.prod_equiv (Equiv.prodComm _ _) ?_ ?_
    · intro p
      simp [L, U, compactPhasePairs]
    · intro p _
      exact norm_sub_rev _ _
  have hnorm (p : Fin n × Fin n) :
      ‖1 - (u p.1 : ℂ) / (u p.2 : ℂ)‖ = a p / ‖(u p.2 : ℂ)‖ := by
    rw [norm_sub_rev, div_sub_one (Units.ne_zero _), norm_div]
  rw [weylDiscriminant_diagonalUnits, norm_prod]
  simp_rw [hnorm]
  rw [Finset.prod_div_distrib, product_offDiag_snd (fun i => ‖(u i : ℂ)‖), hu, one_pow, div_one]
  change Real.sqrt (∏ p ∈ S, a p) = ∏ p ∈ L, a p
  rw [hpart, Finset.prod_union hdis, hswap, ← pow_two]
  exact Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private theorem gapProduct_eq_iterated {n : ℕ} (z : Fin n → ℂ) :
    harrisCompactPhaseGapProduct z =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then ‖z i - z j‖ else 1 := by
  rw [harrisCompactPhaseGapProduct, compactPhasePairs, Finset.prod_filter, ← Finset.univ_product_univ,
    Finset.prod_product]

theorem harrisPhaseGapProduct_snoc {n : ℕ} (z : Fin n → ℂ) (v : ℂ) :
    harrisCompactPhaseGapProduct (Fin.snoc z v) =
      harrisCompactPhaseGapProduct z * ∏ i, ‖z i - v‖ := by
  rw [gapProduct_eq_iterated, gapProduct_eq_iterated, Fin.prod_univ_castSucc]
  have hlast (j : Fin (n + 1)) : ¬Fin.last n < j := not_lt_of_ge (Fin.le_last j)
  simp only [hlast, ite_false, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_lt_last]

theorem harrisPhaseGapProduct_cons {n : ℕ} (v : ℂ) (z : Fin n → ℂ) :
    harrisCompactPhaseGapProduct (Fin.cons v z) =
      (∏ i, ‖v - z i‖) * harrisCompactPhaseGapProduct z := by
  rw [gapProduct_eq_iterated, gapProduct_eq_iterated, Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp

private theorem exp_pair (t : ℝ) : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

/-- The two gaps from a compact phase to the split eigenvalues combine to
twice the difference between the hyperbolic cosine and the real part. -/
theorem harrisSplitCompactEigenvalueGaps (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(Real.exp t : ℂ) - u‖ * ‖(Real.exp (-t) : ℂ) - u‖ = 2 * (Real.cosh t - u.re) := by
  have hu' : u * conj u = 1 := by
    rw [Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
  have hsum : (Real.exp t : ℂ) + (Real.exp (-t) : ℂ) = (2 * Real.cosh t : ℝ) := by
    rw [Real.cosh_eq]
    push_cast
    ring
  have hmul : ((Real.exp t : ℂ) - u) * ((Real.exp (-t) : ℂ) - u) =
      (-(2 * (Real.cosh t - u.re) : ℝ) : ℂ) * u := by
    calc
      _ = (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) + u * u -
          ((Real.exp t : ℂ) + (Real.exp (-t) : ℂ)) * u := by ring
      _ = (u + conj u) * u - (2 * Real.cosh t : ℝ) * u := by
        rw [exp_pair, hsum, add_mul, mul_comm (conj u) u, hu', add_comm (u * u) 1]
      _ = _ := by
        rw [Complex.add_conj]
        push_cast
        ring
  rw [← norm_mul, hmul, norm_mul, hu, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by
    calc
      u.re ≤ ‖u‖ := Complex.re_le_norm u
      _ = 1 := hu
      _ ≤ Real.cosh t := Real.one_le_cosh t))

private def expUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

private theorem norm_expUnit (t : ℝ) : ‖(expUnit t : ℂ)‖ = Real.exp t := by
  change ‖(Real.exp t : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]

/-- The expanding eigenvalue, the compact phases, and the contracting
eigenvalue of a split Cartan element with the common phase removed. -/
def harrisSplitCartanEigenvalues {n : ℕ} (u : Fin n → ℂˣ) (t : ℝ) : Fin (n + 2) → ℂˣ :=
  Fin.snoc (Fin.cons (expUnit t) u) (expUnit (-t))

/-- The discriminant of the split diagonal factors into its two split
eigenvalues, their gaps to the compact phases, and the compact phase gaps. -/
def HarrisSplitWeylEigenvalueGapsStatement : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℂˣ) (t : ℝ), (∀ i, ‖(u i : ℂ)‖ = 1) → 0 ≤ t →
    Real.sqrt ‖weylDiscriminant (Iwasawa.diagonalUnits (harrisSplitCartanEigenvalues u t))‖ =
      (2 * Real.sinh t) * (∏ i, 2 * (Real.cosh t - (u i : ℂ).re)) *
        harrisCompactPhaseGapProduct (fun i => (u i : ℂ))

theorem harrisSplitWeylEigenvalueGaps : HarrisSplitWeylEigenvalueGapsStatement := by
  intro n u t hu ht
  let z := harrisSplitCartanEigenvalues u t
  have hn : (∏ i, ‖(z i : ℂ)‖) = 1 := by
    rw [Fin.prod_univ_castSucc]
    simp only [z, harrisSplitCartanEigenvalues, Fin.snoc_castSucc, Fin.snoc_last, norm_expUnit]
    rw [Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ, norm_expUnit, hu, ← Real.exp_add]
  rw [harrisDiagonalWeylEigenvalueGaps _ z hn]
  have hval : (fun i => (z i : ℂ)) =
      Fin.snoc (Fin.cons (Real.exp t : ℂ) (fun i => (u i : ℂ))) (Real.exp (-t) : ℂ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [z, harrisSplitCartanEigenvalues, expUnit]
    · simp only [z, harrisSplitCartanEigenvalues, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [expUnit]
  rw [hval, harrisPhaseGapProduct_snoc, harrisPhaseGapProduct_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h : ‖(Real.exp t : ℂ) - (Real.exp (-t) : ℂ)‖ = 2 * Real.sinh t := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))), Real.sinh_eq]
    ring
  rw [h, mul_comm (2 * Real.sinh t), ← mul_assoc, mul_assoc (∏ i, ‖(Real.exp t : ℂ) - u i‖)]
  calc
    _ = (2 * Real.sinh t) *
        (∏ i, ‖(Real.exp t : ℂ) - u i‖ * ‖(Real.exp (-t) : ℂ) - u i‖) *
          harrisCompactPhaseGapProduct (fun i => (u i : ℂ)) := by
      rw [Finset.prod_mul_distrib]
      simp_rw [norm_sub_rev (Real.exp (-t) : ℂ)]
      ring
    _ = _ := by simp_rw [harrisSplitCompactEigenvalueGaps t _ (hu _)]

end Langlands.Shimura

import Langlands.Analysis.CoordinateGermDifferentialOperators
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn

/-!
# Estimates for polynomial differential operators on smooth coordinate germs

A coordinate monomial evaluates on a smooth germ as one component of an
iterated Fréchet derivative. Its order is the length of the coordinate word.
This bounds polynomial differential operators by the derivatives through
their total degree. Conversely, expanding each direction in the coordinate
basis bounds the operator norm of a derivative by its coordinate components.
-/

open Filter
open scoped BigOperators Classical ContDiff Topology

namespace Langlands.Analysis

noncomputable section

variable {σ : Type*} [Fintype σ]

local notation "Coordinates" => σ → ℝ

/-- The monomial obtained by multiplying the variables in a finite word. -/
def coordinateWordMonomial {k : ℕ} (a : Fin k → σ) : MvPolynomial σ ℂ :=
  ((List.ofFn a).map MvPolynomial.X).prod

omit [Fintype σ] in
theorem rename_coordinateWordMonomial {τ : Type*} (e : σ → τ) {k : ℕ} (a : Fin k → σ) :
    MvPolynomial.rename e (coordinateWordMonomial a) = coordinateWordMonomial (e ∘ a) := by
  simp only [coordinateWordMonomial, map_list_prod, List.map_map,
    MvPolynomial.rename_X, Function.comp_def, List.ofFn_comp']

private theorem contDiffAt_coordinateJet {f : Coordinates → ℂ} {x : Coordinates}
    (hf : ContDiffAt ℝ ∞ f x) {k : ℕ} (a : Fin k → σ) :
    ContDiffAt ℝ ∞ (fun y => iteratedFDeriv ℝ k f y (fun i => Pi.single (a i) 1)) x :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Coordinates) ℂ
      (fun i => Pi.single (a i) 1)).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by simp)))

private theorem coordinateGermDifferential_ofFn {f : Coordinates → ℂ} {x : Coordinates}
    (hf : ContDiffAt ℝ ∞ f x) {k : ℕ} (a : Fin k → σ) :
    coordinateGermDifferential x ((List.ofFn a).map MvPolynomial.X).prod (SmoothComplexGerm.ofFun hf) =
      SmoothComplexGerm.ofFun (contDiffAt_coordinateJet hf a) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil, map_one, Module.End.one_apply]
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => (iteratedFDeriv_zero_apply _).symm
  | succ k ih =>
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      coordinateGermDifferential_X, ih]
    change SmoothComplexGerm.directionalDerivative x (Pi.single (a 0) 1) _ = _
    rw [SmoothComplexGerm.directionalDerivative_ofFun]
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    have hfinite : ContDiffAt ℝ (k + 1 : ℕ) f x := hf.of_le (by simp)
    filter_upwards [hfinite.eventually (by simp)] with y hy
    have hd := (hy.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (i := k)
      (by exact_mod_cast (show 1 + k ≤ k + 1 by omega))).differentiableAt_one
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun i => Pi.single (a i) 1)).symm

/-- The value of a monomial differential operator is the corresponding
    coordinate component of the iterated Fréchet derivative. -/
theorem eval_coordinateGermDifferential_ofFn {f : Coordinates → ℂ} {x : Coordinates}
    (hf : ContDiffAt ℝ ∞ f x) {k : ℕ} (a : Fin k → σ) :
    SmoothComplexGerm.eval x
      (coordinateGermDifferential x (coordinateWordMonomial a) (SmoothComplexGerm.ofFun hf)) =
      iteratedFDeriv ℝ k f x (fun i => Pi.single (a i) 1) := by
  rw [coordinateWordMonomial, coordinateGermDifferential_ofFn hf, SmoothComplexGerm.eval_ofFun]

omit [Fintype σ] in
private theorem monomial_one_eq_list_prod (d : σ →₀ ℕ) :
    MvPolynomial.monomial d (1 : ℂ) = (d.toMultiset.toList.map MvPolynomial.X).prod := by
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)]
  simp [MvPolynomial.monomial_eq]

/-- A jet bound through the total degree of a symbol controls its differential
    operator with a constant given by the sum of absolute coefficients. -/
theorem norm_eval_coordinateGermDifferential_le {f : Coordinates → ℂ} {x : Coordinates}
    (P : MvPolynomial σ ℂ) (hf : ContDiffAt ℝ ∞ f x) {B : ℝ}
    (hB : ∀ k ≤ P.totalDegree, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    ‖SmoothComplexGerm.eval x (coordinateGermDifferential x P (SmoothComplexGerm.ofFun hf))‖ ≤
      (∑ d ∈ P.support, ‖P.coeff d‖) * B := by
  let E := SmoothComplexGerm.eval x
  let D := coordinateGermDifferential x
  let g := SmoothComplexGerm.ofFun hf
  have hscalar (c : ℂ) (a : SmoothComplexGerm x) : E (c • a) = c * E a := by
    induction a using SmoothComplexGerm.inductionOn with
    | h f hf => rfl
  have hmono (d : σ →₀ ℕ) (hd : d ∈ P.support) :
      ‖E (D (MvPolynomial.monomial d 1) g)‖ ≤ B := by
    let s := d.toMultiset.toList
    have hlen : s.length ≤ P.totalDegree := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact MvPolynomial.le_totalDegree hd
    have he : MvPolynomial.monomial d (1 : ℂ) = coordinateWordMonomial s.get := by
      rw [coordinateWordMonomial, List.ofFn_get, monomial_one_eq_list_prod]
    change ‖SmoothComplexGerm.eval x (D (MvPolynomial.monomial d 1) g)‖ ≤ B
    rw [he, eval_coordinateGermDifferential_ofFn hf]
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using hB s.length hlen
  have heval : E (D P g) = ∑ d ∈ P.support, P.coeff d * E (D (MvPolynomial.monomial d 1) g) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_one (P.coeff d), ← MvPolynomial.C_mul_monomial, map_mul,
      Module.End.mul_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, hscalar, mul_one]
  change ‖E (D P g)‖ ≤ _
  rw [heval, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hmono d hd) (norm_nonneg _))

/-- A uniform bound on the coordinate components of a multilinear map
    controls its operator norm on real functions on a finite set. -/
theorem opNorm_le_card_mul_of_coordinate_bound {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Coordinates) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a : Fin k → σ, ‖T (fun i => Pi.single (a i) 1)‖ ≤ B) :
    ‖T‖ ≤ (Fintype.card (Fin k → σ) : ℝ) * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : (fun i => ∑ j : σ, m i j • Pi.single j (1 : ℝ)) = m := by
    ext i j
    simp [Pi.single_apply]
  have he : T m = ∑ a : Fin k → σ, (∏ i : Fin k, m i (a i)) • T (fun i => Pi.single (a i) 1) := by
    conv_lhs => rw [← hm]
    change T.toMultilinearMap _ = _
    rw [T.toMultilinearMap.map_sum]
    simp only [ContinuousMultilinearMap.coe_coe, T.map_smul_univ]
  calc
    ‖T m‖ ≤ ∑ a : Fin k → σ, ‖(∏ i : Fin k, m i (a i)) • T (fun i => Pi.single (a i) 1)‖ := by
      rw [he]
      exact norm_sum_le _ _
    _ ≤ ∑ _ : Fin k → σ, (∏ i : Fin k, ‖m i‖) * B := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm (m i) (a i))) (h a) (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp [mul_comm B, mul_assoc]

end

end Langlands.Analysis

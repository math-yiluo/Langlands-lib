import Langlands.Representation.NormalizedIntertwining.Archimedean.ProductParameterDominance
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardBlockRefinement

/-! # The sum of squared exponents of a twisted parameter union -/

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean

/-- Sum of squares of the real exponents, with the exponent of each block counted
according to the rank of the block. The variable `v` shifts every exponent. -/
noncomputable def realParameterSquareSum (ds : List RealBlock) (v : ℝ) : ℝ :=
  (ds.map fun x => (x.rank : ℝ) * (realBlockExponent x + v) ^ 2).sum

/-- Sum of squares of the real parts of complex exponents after a common shift. -/
noncomputable def complexParameterSquareSum (ds : List ComplexCharacterData) (v : ℝ) : ℝ :=
  (ds.map fun x => (x.exponent.re + v) ^ 2).sum

theorem realParameterSquareSum_eq_exponentList (ds : List RealBlock) (v : ℝ) :
    realParameterSquareSum ds v =
      ((realLanglandsExponentList ds).map fun x => (x + v) ^ 2).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [RealLanglandsDominance.realLanglandsExponentList_cons, List.map_append,
      List.sum_append, ← ih]
    simp [realParameterSquareSum, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem realParameterSquareSum_of_perm {ds es : List RealBlock} (h : ds.Perm es) (v : ℝ) :
    realParameterSquareSum ds v = realParameterSquareSum es v :=
  (h.map _).sum_eq

theorem complexParameterSquareSum_of_perm {ds es : List ComplexCharacterData}
    (h : ds.Perm es) (v : ℝ) :
    complexParameterSquareSum ds v = complexParameterSquareSum es v :=
  (h.map _).sum_eq

private theorem sum_map_twistedParameterUnion {A : Type} {c : ℕ} (twist : ℝ → A → A)
    (f : A → ℝ) (ds : Fin c → List A) (v : Fin c → ℝ) :
    ((twistedParameterUnion twist ds v).map f).sum =
      ∑ i, ((ds i).map fun x => f (twist (v i) x)).sum := by
  simp only [twistedParameterUnion, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.sum_ofFn, List.map_map, Function.comp_def]

theorem realParameterSquareSum_twistedParameterUnion {c : ℕ}
    (ds : Fin c → List RealBlock) (v : Fin c → ℝ) :
    realParameterSquareSum (twistedParameterUnion RealLeviSlices.twistBlock ds v) 0 =
      ∑ i, realParameterSquareSum (ds i) (v i) := by
  simp only [realParameterSquareSum, add_zero, sum_map_twistedParameterUnion,
    RealLeviSlices.rank_twistBlock, RealLeviSlices.realBlockExponent_twistBlock]

theorem complexParameterSquareSum_twistedParameterUnion {c : ℕ}
    (ds : Fin c → List ComplexCharacterData) (v : Fin c → ℝ) :
    complexParameterSquareSum
      (twistedParameterUnion (fun v x => characterOfParams x.weight (x.exponent + v)) ds v) 0 =
      ∑ i, complexParameterSquareSum (ds i) (v i) := by
  simp only [complexParameterSquareSum, add_zero, sum_map_twistedParameterUnion,
    characterOfParams_exponent, Complex.add_re, Complex.ofReal_re]

/-- Strict decrease at one coordinate strictly decreases the sum over the
entire family. -/
theorem sum_update_lt {A : Type} {c : ℕ} {a : Fin c → A} {j : Fin c} {e : A}
    {f : Fin c → A → ℝ} (h : f j e < f j (a j)) :
    ∑ i, f i (Function.update a j e i) < ∑ i, f i (a i) := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using h.le
    · rw [Function.update_of_ne hij]
  · exact ⟨j, Finset.mem_univ _, by simpa only [Function.update_self] using h⟩

end Langlands.NormalizedIntertwining.Archimedean

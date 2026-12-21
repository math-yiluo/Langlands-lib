import Langlands.Analysis.SmoothCoordinatePolynomialApproximationProof
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Polynomial approximants with polynomially bounded translate spaces

A smooth profile `Φ` of finitely many real coordinates `ι` is approximated, at every power rate
and uniformly on a compact set `S`, by polynomials of degree linear in the approximation index.
When translation acts on the coordinates by polynomials of bounded degree in auxiliary real
coordinates `κ`, the translates of the approximants lie in spaces of polynomial functions of `κ`
whose dimension grows polynomially in the index.
-/

noncomputable section

open scoped ContDiff
open MvPolynomial

set_option autoImplicit false

namespace Langlands.Analysis

namespace PolynomialTranslate

/-- Substituting polynomials of total degree at most `D` into a polynomial of total degree `N`
gives total degree at most `D * N`. -/
theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R] (Q : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) (D : ℕ) (hQ : ∀ i, (Q i).totalDegree ≤ D) :
    (bind₁ Q P).totalDegree ≤ D * P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (Q i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, D * s i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
          (by rw [mul_comm D]; exact Nat.mul_le_mul_left _ (hQ i))
    _ = D * (s.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ D * P.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hs)

variable {K : Type*} {M : Type*}

/-- Evaluation of complex polynomials in the real coordinates `κ k`, as a linear map to
functions of `k`. -/
def evalCoordinates (κ : K → M → ℝ) : MvPolynomial M ℂ →ₗ[ℂ] (K → ℂ) :=
  LinearMap.pi fun k => (aeval fun m => (κ k m : ℂ)).toLinearMap

theorem evalCoordinates_apply (κ : K → M → ℝ) (P : MvPolynomial M ℂ) (k : K) :
    evalCoordinates κ P k = P.eval fun m => (κ k m : ℂ) := by
  simp [evalCoordinates]

/-- The functions `k ↦ P (κ k)` for complex polynomials `P` of total degree at most `N`. -/
def coordinatePolynomials (κ : K → M → ℝ) (N : ℕ) : Submodule ℂ (K → ℂ) :=
  (restrictTotalDegree M ℂ N).map (evalCoordinates κ)

theorem mem_coordinatePolynomials (κ : K → M → ℝ) (N : ℕ) (P : MvPolynomial M ℂ)
    (hP : P.totalDegree ≤ N) :
    (fun k => P.eval fun m => (κ k m : ℂ)) ∈ coordinatePolynomials κ N := by
  refine ⟨P, (mem_restrictTotalDegree _ _ _).mpr hP, ?_⟩
  funext k
  exact evalCoordinates_apply κ P k

variable [Finite M]

instance (κ : K → M → ℝ) (N : ℕ) : FiniteDimensional ℂ (coordinatePolynomials κ N) := by
  unfold coordinatePolynomials
  infer_instance

/-- The number of exponent vectors of total degree at most `N` is at most `(N + 1)^card M`. -/
theorem finrank_restrictTotalDegree_le [Fintype M] (N : ℕ) :
    Module.finrank ℂ (restrictTotalDegree M ℂ N) ≤ (N + 1) ^ Fintype.card M := by
  classical
  let s : Set (M →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ N}
  have hb := Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ s)
  have hle : ∀ n ∈ s, ∀ i, n i ≤ N := by
    intro n hn i
    rcases eq_or_ne (n i) 0 with h | h
    · exact h.trans_le N.zero_le
    · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)).trans hn
  have hinj : Function.Injective
      (fun n : s => (fun i => (⟨n.1 i, Nat.lt_succ_of_le (hle n.1 n.2 i)⟩ : Fin (N + 1)))) := by
    intro a b hab
    apply Subtype.ext
    ext i
    have := congrFun hab i
    simpa using congrArg Fin.val this
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := M → Fin (N + 1)), Fintype.card_fun, Fintype.card_fin] at hcard
  change Module.finrank ℂ (restrictSupport ℂ s) ≤ _
  rw [hb]
  exact hcard

theorem finrank_coordinatePolynomials_le [Fintype M] (κ : K → M → ℝ) (N : ℕ) :
    Module.finrank ℂ (coordinatePolynomials κ N) ≤ (N + 1) ^ Fintype.card M :=
  (Submodule.finrank_map_le _ _).trans (finrank_restrictTotalDegree_le N)

end PolynomialTranslate

open PolynomialTranslate

/-- **Polynomial approximants with polynomially bounded translate spaces.**
Let `ι : X → (J → ℝ)` be continuous and `f = Φ ∘ ι` with `Φ` smooth, and let `f` vanish
outside a compact set `S` that is invariant under the maps `T k`. Suppose every coordinate of
`ι (T k y)` is a complex polynomial of total degree at most `D` in the real coordinates `κ k`.
Then there are approximants `a n`, equal to `f` outside `S`, with uniform error
`C / (n + 1)^r` for any prescribed `r`, such that each family `k ↦ a n (T k y)` lies in a
finite-dimensional space of dimension at most `B (n + 1)^(card M)`. -/
theorem exists_polynomialTranslateApproximation
    {X K : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {J M : Type} [Fintype J] [Fintype M]
    (T : K → X → X) (ι : X → J → ℝ) (hι : Continuous ι) (κ : K → M → ℝ)
    (D : ℕ) (Q : X → J → MvPolynomial M ℂ) (hQdeg : ∀ y j, (Q y j).totalDegree ≤ D)
    (hQ : ∀ k y j, ((ι (T k y) j : ℝ) : ℂ) = (Q y j).eval fun m => (κ k m : ℂ))
    (f : X → ℂ) (Φ : (J → ℝ) → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hf : ∀ y, f y = Φ (ι y))
    (S : Set X) (hS : IsCompact S) (hSinv : ∀ k y, T k y ∈ S ↔ y ∈ S)
    (hfS : ∀ y, y ∉ S → f y = 0) :
    ∃ d : ℕ, ∀ r : ℕ, ∃ (B C : ℝ) (a : ℕ → X → ℂ) (E : ℕ → Submodule ℂ (K → ℂ)),
      0 ≤ B ∧ 0 ≤ C ∧ (∀ n, Measurable (a n)) ∧ (∀ n y, y ∉ S → f y = a n y) ∧
      (∀ n y, ‖f y - a n y‖ ≤ C / ((n : ℝ) + 1) ^ r) ∧
      (∀ n, FiniteDimensional ℂ (E n)) ∧
      (∀ n, (Module.finrank ℂ (E n) : ℝ) ≤ B * ((n : ℝ) + 1) ^ d) ∧
      (∀ n y, (fun k => a n (T k y)) ∈ E n) := by
  classical
  refine ⟨Fintype.card M, fun r => ?_⟩
  -- a box containing the coordinates of `S`
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ y ∈ S, ‖ι y‖ ≤ R₀ :=
    hS.exists_bound_of_continuousOn hι.continuousOn
  set R : ℝ := max R₀ 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbox : ∀ y ∈ S, ∀ j, |ι y j| ≤ R := fun y hy j =>
    ((norm_le_pi_norm (ι y) j).trans (hR₀ y hy)).trans (le_max_left _ _)
  -- polynomial approximation of `Φ`, with a trivial parameter
  obtain ⟨C, hC, P, hPdeg, hP⟩ :=
    smoothCoordinatePolynomialApproximation.{0, 0} J ℝ {0} isCompact_singleton R hRpos
      (fun z => Φ z.1) (hΦ.comp contDiff_fst) r
  let g : ℕ → X → ℂ := fun n y => (P n 0).eval fun i => (ι y i : ℂ)
  have hg : ∀ n, Continuous (g n) := fun n =>
    (MvPolynomial.continuous_eval (P n 0)).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hι))
  let a : ℕ → X → ℂ := fun n => S.indicator (g n)
  let N : ℕ → ℕ := fun n => D * (Fintype.card J * n)
  let B : ℝ := ((D * Fintype.card J + 1 : ℕ) : ℝ) ^ Fintype.card M
  refine ⟨B, C, a, fun n => coordinatePolynomials κ (N n), by positivity, hC, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro n
    exact (hg n).measurable.indicator hS.isClosed.measurableSet
  · intro n y hy
    simp [a, Set.indicator_of_notMem hy, hfS y hy]
  · intro n y
    by_cases hy : y ∈ S
    · simp only [a, Set.indicator_of_mem hy, hf y]
      exact hP n 0 rfl (ι y) (hbox y hy)
    · simp only [a, Set.indicator_of_notMem hy, hfS y hy, sub_zero, norm_zero]
      positivity
  · intro n
    infer_instance
  · intro n
    have h1 := finrank_coordinatePolynomials_le κ (N n)
    have h2 : ((N n + 1 : ℕ) : ℝ) ≤ ((D * Fintype.card J + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
      show ((D * (Fintype.card J * n) + 1 : ℕ) : ℝ) ≤ _
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (0 : ℝ) ≤ (D : ℝ) * Fintype.card J := by positivity
      nlinarith
    calc (Module.finrank ℂ (coordinatePolynomials κ (N n)) : ℝ)
        ≤ ((N n + 1 : ℕ) : ℝ) ^ Fintype.card M := by exact_mod_cast h1
      _ ≤ (((D * Fintype.card J + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) ^ Fintype.card M :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = B * ((n : ℝ) + 1) ^ Fintype.card M := by rw [mul_pow]
  · intro n y
    by_cases hy : y ∈ S
    · have hfun : (fun k => a n (T k y)) =
          fun k => (bind₁ (Q y) (P n 0)).eval fun m => (κ k m : ℂ) := by
        funext k
        simp only [a, Set.indicator_of_mem ((hSinv k y).mpr hy), g, hQ k y]
        exact (aeval_bind₁ (fun m => (κ k m : ℂ)) (Q y) (P n 0)).symm
      rw [hfun]
      apply mem_coordinatePolynomials
      exact (totalDegree_bind₁_le _ _ D (hQdeg y)).trans (Nat.mul_le_mul_left _ (hPdeg n 0))
    · have hfun : (fun k => a n (T k y)) = 0 := by
        funext k
        simp [a, Set.indicator_of_notMem (mt (hSinv k y).mp hy)]
      rw [hfun]
      exact Submodule.zero_mem _

end Langlands.Analysis

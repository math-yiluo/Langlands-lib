import Langlands.Analysis.HolomorphicSystemSliceExpansion
import Langlands.Representation.RealReductive.CoefficientSeriesRegrouping

/-! # Logarithmic terms in the fixed split basis -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open Langlands.Analysis

universe u v i j w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

local notation "Polynomials" => MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ
local notation "basis" => Module.finBasis ℝ P.splitPart
local notation "evalAt" =>
  (fun H : P.splitPart => MvPolynomial.eval fun i => (Module.Basis.repr basis H i : ℂ))

/-- The linear form with coordinate weights `μ` in the real linear coordinates `L`. -/
def coordinateWeight {A : Type*} [Fintype A] (L : P.splitPart →ₗ[ℝ] (A → ℝ))
    (μ : A → ℂ) : P.ComplexDual :=
  ∑ i, μ i • (Complex.ofRealCLM.toLinearMap.comp ((LinearMap.proj i).comp L))

@[simp] theorem coordinateWeight_apply {A : Type*} [Fintype A]
    (L : P.splitPart →ₗ[ℝ] (A → ℝ)) (μ : A → ℂ) (H : P.splitPart) :
    coordinateWeight L μ H = ∑ i, μ i * (L H i : ℂ) := by
  change (∑ i, μ i • (Complex.ofRealCLM.toLinearMap.comp ((LinearMap.proj i).comp L))) H = _
  simp [smul_eq_mul]

/-- A complex-valued real linear form written as a polynomial of degree at most one. -/
def linearPolynomial (ℓ : P.ComplexDual) : Polynomials :=
  ∑ i, MvPolynomial.C (ℓ (basis i)) * MvPolynomial.X i

@[simp] theorem eval_linearPolynomial (ℓ : P.ComplexDual) (H : P.splitPart) :
    evalAt H (linearPolynomial ℓ) = ℓ H := by
  have h := congrArg (fun T => ℓ T) ((basis).sum_repr H)
  simp only [map_sum, map_smul, Complex.real_smul] at h
  simpa [linearPolynomial, mul_comm] using h

theorem totalDegree_linearPolynomial_le (ℓ : P.ComplexDual) :
    (linearPolynomial ℓ).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private def choosePolynomial (p : Polynomials) (n : ℕ) : Polynomials :=
  MvPolynomial.C (n.factorial : ℂ)⁻¹ *
    ∏ k ∈ Finset.range n, (p - MvPolynomial.C (k : ℂ))

private theorem eval_choosePolynomial (p : Polynomials) (n : ℕ) (H : P.splitPart) :
    evalAt H (choosePolynomial p n) = Ring.choose (evalAt H p) n := by
  rw [Ring.choose_eq_smul]
  have heval (a : ℂ) (m : ℕ) :
      (descPochhammer ℤ m).smeval a = ∏ k ∈ Finset.range m, (a - (k : ℂ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_natCast]
  rw [heval]
  simp [choosePolynomial, smul_eq_mul]

private theorem totalDegree_choosePolynomial_le {p : Polynomials}
    (hp : p.totalDegree ≤ 1) (n : ℕ) : (choosePolynomial p n).totalDegree ≤ n := by
  unfold choosePolynomial
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    ∑ k ∈ Finset.range n, (p - MvPolynomial.C (k : ℂ)).totalDegree ≤
        ∑ _k ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro k _
      rw [sub_eq_add_neg, ← map_neg MvPolynomial.C]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hp (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    _ = n := by simp

variable {I : Type i} {J : Type j} [Fintype I] [Fintype J] [DecidableEq J]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (L : P.splitPart →ₗ[ℝ] (I ⊕ J → ℝ))

local notation "coord" =>
  (fun a => ParabolicPair.ComplexDual.ofReal P (LinearMap.comp (LinearMap.proj a) L))
local notation "period" => (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- The polynomial part of a mixed central and logarithmic term after applying a scalar
linear functional. The root polynomial uses the binomial basis of the logarithmic system. -/
def logarithmicTermPolynomial (d : I → ℕ) (b : J → ℕ) (c : (J → ℕ) → V)
    (ℓ : V →ₗ[ℂ] ℂ) : Polynomials :=
  (∏ i, linearPolynomial (coord (Sum.inl i)) ^ d i) *
    ∑ k ∈ Fintype.piFinset (fun j => Finset.range (b j)),
      MvPolynomial.C (ℓ (c k)) *
        ∏ j, choosePolynomial (linearPolynomial (period • coord (Sum.inr j))) (k j)

theorem totalDegree_logarithmicTermPolynomial_le (d : I → ℕ) (b : J → ℕ)
    (c : (J → ℕ) → V) (ℓ : V →ₗ[ℂ] ℂ) :
    (logarithmicTermPolynomial L d b c ℓ).totalDegree ≤ (∑ i, d i) + ∑ j, b j := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (MvPolynomial.totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left (d i) (totalDegree_linearPolynomial_le (coord (Sum.inl i))))
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro j _
    exact (totalDegree_choosePolynomial_le (totalDegree_linearPolynomial_le _) _).trans
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)).le

theorem polynomialTerm_logarithmicTermPolynomial (μ : I → ℂ) (κ : J → ℂ)
    (d : I → ℕ) (b : J → ℕ) (c : (J → ℕ) → (J → ℕ) → V)
    (n : J → ℕ) (ℓ : V →ₗ[ℂ] ℂ) (H : P.splitPart) :
    polynomialTerm (coordinateWeight L (Sum.elim μ (fun j => κ j + (n j : ℂ))) +
      ParabolicPair.ComplexDual.ofReal P P.rho) (logarithmicTermPolynomial L d b (fun k => c k n) ℓ) H =
      ℓ (coordinateExponentialMonomial μ d (fun i => (L H (Sum.inl i) : ℂ)) •
        logarithmicSeriesTerm κ b c n (fun j => (L H (Sum.inr j) : ℂ))) := by
  have hweight : (coordinateWeight L (Sum.elim μ (fun j => κ j + (n j : ℂ))) +
      ParabolicPair.ComplexDual.ofReal P P.rho) H - (P.rho H : ℂ) =
      (∑ i, μ i * (L H (Sum.inl i) : ℂ)) + ∑ j, (κ j + (n j : ℂ)) * (L H (Sum.inr j) : ℂ) := by
    change coordinateWeight L _ H + (P.rho H : ℂ) - (P.rho H : ℂ) = _
    rw [add_sub_cancel_right, coordinateWeight_apply, Fintype.sum_sum_type]
    rfl
  simp only [polynomialTerm, hweight, Complex.exp_add, logarithmicTermPolynomial, map_mul,
    map_sum, map_prod, map_pow, MvPolynomial.eval_C, eval_choosePolynomial, eval_linearPolynomial,
    coordinateExponentialMonomial, logarithmicSeriesTerm, map_smul, smul_eq_mul,
    logarithmicPeriodParameter, div_eq_mul_inv]
  have hcoord (a : I ⊕ J) : coord a H = (L H a : ℂ) := rfl
  have hperiod (j : J) : (period • coord (Sum.inr j)) H = (L H (Sum.inr j) : ℂ) * period :=
    mul_comm _ _
  simp only [hcoord, hperiod]
  have hsum : (∑ k ∈ Fintype.piFinset (fun j => Finset.range (b j)),
      ℓ (c k n) * ∏ j, Ring.choose ((L H (Sum.inr j) : ℂ) * period) (k j)) =
      ∑ k ∈ Fintype.piFinset (fun j => Finset.range (b j)),
        (∏ j, Ring.choose ((L H (Sum.inr j) : ℂ) * period) (k j)) * ℓ (c k n) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  ac_rfl

end Langlands.RealReductive.CoefficientExpansion

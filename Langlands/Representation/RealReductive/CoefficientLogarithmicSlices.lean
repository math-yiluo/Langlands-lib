import Langlands.Analysis.LogarithmicPolynomialRegrouping
import Langlands.Representation.RealReductive.CoefficientSeriesRegrouping

/-! # Affine logarithmic slices of coefficient expansions -/

noncomputable section

open Set MvPolynomial
open scoped Classical
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {ι : Type*} [Fintype ι] {X : Type x}

/-- The coordinate tuple of the normalized exponent on the direction of a logarithmic
slice. -/
def affineLogarithmicWeight (L : (ι → ℝ) →ₗ[ℝ] P.splitPart) (ν : P.ComplexDual) (i : ι) : ℂ :=
  ν (L (Pi.basisFun ℝ ι i)) - (P.rho (L (Pi.basisFun ℝ ι i)) : ℂ)

theorem logarithmicExponentEvaluation_affineLogarithmicWeight
    (L : (ι → ℝ) →ₗ[ℝ] P.splitPart) (ν : P.ComplexDual) (x : ι → ℝ) :
    logarithmicExponentEvaluation (affineLogarithmicWeight L ν) x =
      ν (L x) - (P.rho (L x) : ℂ) := by
  let w : P.splitPart →ₗ[ℝ] ℂ := ν - ParabolicPair.ComplexDual.ofReal P P.rho
  have hw (H : P.splitPart) : w H = ν H - (P.rho H : ℂ) := rfl
  have he := congrArg (w.comp L) ((Pi.basisFun ℝ ι).sum_repr x)
  simp only [map_sum, map_smul, LinearMap.comp_apply, Pi.basisFun_repr, Complex.real_smul] at he
  simpa only [logarithmicExponentEvaluation, LinearMap.coe_mk, AddHom.coe_mk,
    affineLogarithmicWeight, hw, mul_comm] using he

private def affineLogarithmicCoordinate (L : (ι → ℝ) →ₗ[ℝ] P.splitPart) (T : P.splitPart)
    (i : Fin (Module.finrank ℝ P.splitPart)) : MvPolynomial ι ℂ :=
  let b := Module.finBasis ℝ P.splitPart
  C (b.repr T i : ℂ) + ∑ j, C (b.repr (L (Pi.basisFun ℝ ι j)) i : ℂ) * MvPolynomial.X j

private theorem eval_affineLogarithmicCoordinate (L : (ι → ℝ) →ₗ[ℝ] P.splitPart)
    (T : P.splitPart) (x : ι → ℝ) (i : Fin (Module.finrank ℝ P.splitPart)) :
    eval (fun j => (x j : ℂ)) (affineLogarithmicCoordinate L T i) =
      ((Module.finBasis ℝ P.splitPart).repr (L x + T) i : ℂ) := by
  let b := Module.finBasis ℝ P.splitPart
  have he := congrArg ((b.coord i).comp L) ((Pi.basisFun ℝ ι).sum_repr x)
  simp only [map_sum, map_smul, LinearMap.comp_apply, Pi.basisFun_repr, smul_eq_mul] at he
  change ∑ j, x j * b.repr (L (Pi.basisFun ℝ ι j)) i = b.repr (L x) i at he
  change _ = (b.repr (L x + T) i : ℂ)
  simp only [affineLogarithmicCoordinate, map_add, eval_C, map_sum, map_mul, eval_X,
    Finsupp.add_apply, Complex.ofReal_add]
  rw [← he, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, mul_comm]
  exact add_comm _ _

private theorem totalDegree_affineLogarithmicCoordinate_le
    (L : (ι → ℝ) →ₗ[ℝ] P.splitPart) (T : P.splitPart)
    (i : Fin (Module.finrank ℝ P.splitPart)) :
    (affineLogarithmicCoordinate L T i).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp)))

variable (E : CoefficientExpansion P X)
  (L : (ι → ℝ) →ₗ[ℝ] P.splitPart) (T : P.splitPart)

private def affineLogarithmicPolynomial (ν : P.ComplexDual) (k : X) : MvPolynomial ι ℂ :=
  Complex.exp (ν T - (P.rho T : ℂ)) • bind₁ (affineLogarithmicCoordinate L T) (E.polynomial ν k)

private theorem totalDegree_affineLogarithmicPolynomial_le (ν : P.ComplexDual) (k : X) :
    (E.affineLogarithmicPolynomial L T ν k).totalDegree ≤ E.degreeBound := by
  unfold affineLogarithmicPolynomial
  refine (totalDegree_smul_le _ _).trans ?_
  change ((E.polynomial ν k).eval₂ C (affineLogarithmicCoordinate L T)).totalDegree ≤ E.degreeBound
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i ∈ m.support, m i := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (m i)
          (totalDegree_affineLogarithmicCoordinate_le L T i))
    _ ≤ (E.polynomial ν k).totalDegree := le_totalDegree hm
    _ ≤ E.degreeBound := E.totalDegree_le ν k

private theorem logarithmicPolynomialTerm_affineLogarithmicPolynomial
    (ν : P.ComplexDual) (k : X) (x : ι → ℝ) :
    logarithmicPolynomialTerm (E.affineLogarithmicPolynomial L T ν k)
      (affineLogarithmicWeight L ν) x = E.term ν k (L x + T) := by
  have hev : eval (fun i => (x i : ℂ)) (bind₁ (affineLogarithmicCoordinate L T) (E.polynomial ν k)) =
      E.coefficient ν k (L x + T) := by
    change (aeval _) (bind₁ _ _) = _
    rw [aeval_bind₁]
    change eval (fun i => eval (fun j => (x j : ℂ)) (affineLogarithmicCoordinate L T i))
      (E.polynomial ν k) = _
    simp only [eval_affineLogarithmicCoordinate, coefficient]
  rw [logarithmicPolynomialTerm, logarithmicExponentEvaluation_affineLogarithmicWeight,
    affineLogarithmicPolynomial, smul_eq_C_mul, map_mul, eval_C, hev, mul_comm (Complex.exp _),
    mul_assoc, ← Complex.exp_add, term]
  congr 2
  simp only [map_add, Complex.ofReal_add]
  ring

/-- Collect a normalized coefficient expansion by its weights along an affine slice.
Absolute convergence on a product of half-lines yields a polynomial on each fiber.
The fiber formula holds on the entire slice. -/
theorem exists_regrouping_affineLogarithmicSlice (k : X) (r : ι → ℝ) (F : (ι → ℝ) → ℂ)
    (hs : ∀ x, (∀ i, x i < r i) → (Summable fun ν => ‖E.term ν k (L x + T)‖) ∧
      HasSum (fun ν => E.term ν k (L x + T)) (F x)) :
    ∃ q : (ι → ℂ) → MvPolynomial ι ℂ,
      (∀ η, (q η).totalDegree ≤ E.degreeBound) ∧
      {η | q η ≠ 0} ⊆ affineLogarithmicWeight L '' E.exponents ∧
      (∀ η x, HasSum (fun ν : {ν // affineLogarithmicWeight L ν = η} => E.term ν.val k (L x + T))
        (logarithmicPolynomialTerm (q η) η x)) ∧
      ∀ x, (∀ i, x i < r i) →
        (Summable fun η => ‖logarithmicPolynomialTerm (q η) η x‖) ∧
        HasSum (fun η => logarithmicPolynomialTerm (q η) η x) (F x) := by
  let U : Set (ι → ℝ) := {x | ∀ i, x i < r i}
  have hU : IsOpen U := by
    have he : U = ⋂ i, {x : ι → ℝ | x i < r i} := by ext x; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hne : U.Nonempty := ⟨fun i => r i - 1, fun i => sub_lt_self _ zero_lt_one⟩
  have habs : ∀ x ∈ U, Summable (fun ν => ‖logarithmicPolynomialTerm
      (E.affineLogarithmicPolynomial L T ν k) (affineLogarithmicWeight L ν) x‖) := by
    intro x hx
    simpa only [E.logarithmicPolynomialTerm_affineLogarithmicPolynomial] using (hs x hx).1
  choose q hq hsum using fun η => exists_regroupedLogarithmicPolynomial
    (affineLogarithmicWeight L) (fun ν => E.affineLogarithmicPolynomial L T ν k) E.degreeBound
    hU hne (fun ν => E.totalDegree_affineLogarithmicPolynomial_le L T ν k) habs η
  simp only [E.logarithmicPolynomialTerm_affineLogarithmicPolynomial] at hsum
  refine ⟨q, hq, ?_, hsum, ?_⟩
  · intro η hη
    by_contra hn
    have hz (x : ι → ℝ) (ν : {ν // affineLogarithmicWeight L ν = η}) : E.term ν.val k (L x + T) = 0 := by
      have hc : E.coefficient ν.val k (L x + T) = 0 := by
        by_contra hc
        exact hn ⟨ν.val, ⟨k, L x + T, hc⟩, ν.property⟩
      rw [term, hc, zero_mul]
    have hpoly : q η = 0 := by
      apply mvPolynomial_eq_of_eval_eq_on_open isOpen_univ (Set.univ_nonempty (α := ι → ℝ))
      intro x _
      have h := hsum η x
      simp only [hz] at h
      have hv := h.unique hasSum_zero
      simpa only [map_zero] using (mul_eq_zero.mp hv).resolve_right (Complex.exp_ne_zero _)
    exact hη hpoly
  · intro x hx
    simp_rw [← (hsum _ x).tsum_eq]
    exact ⟨summable_norm_tsum_fiberwise (hs x hx).1 _, (hs x hx).2.tsum_fiberwise _⟩

end Langlands.RealReductive.CoefficientExpansion

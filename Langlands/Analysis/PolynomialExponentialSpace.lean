import Langlands.Analysis.PolynomialExponentialArithmetic
import Langlands.Global.AdelicExponentPolynomialIntegral

/-! # Finite-dimensional spaces of polynomial exponential functions

For finitely many real-linear forms `ℓ_i : V → ℂ` and a degree bound `d`, the functions
`∑_i P_i e^{ℓ_i}` with polynomial functions `P_i` of degree at most `d` form a finite-dimensional
complex space `polyExpSpace ℓ d` when `V` is finite-dimensional. It connects the classes
`PE_{≤ l}(A)` of Lapid 2011, §4 (p.316) (`IsPolyExpWithin`) with the Library lemma
`InductionStages.integral_mem` (an integral of functions in a finite-dimensional space lies in that
space). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Global (polynomialFunctions finiteDimensional_polynomialFunctions
  polynomialFunctions_mono)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- The linear map `(P_i)_i ↦ ∑_i P_i e^{ℓ_i}` on families of polynomial functions of degree at
most `d`. -/
def polyExpCombination (ℓ : ι → V →ₗ[ℝ] ℂ) (d : ℕ) :
    (ι → polynomialFunctions V d) →ₗ[ℂ] (V → ℂ) where
  toFun P := fun v => ∑ i, (P i : V → ℂ) v * Complex.exp (ℓ i v)
  map_add' P Q := by
    funext v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    funext v
    simp [Finset.mul_sum, mul_assoc]

theorem polyExpCombination_apply (ℓ : ι → V →ₗ[ℝ] ℂ) (d : ℕ) (P : ι → polynomialFunctions V d)
    (v : V) : polyExpCombination ℓ d P v = ∑ i, (P i : V → ℂ) v * Complex.exp (ℓ i v) := rfl

/-- The space of the functions `∑_i P_i e^{ℓ_i}` with polynomial functions `P_i` of degree at
most `d`. -/
def polyExpSpace (ℓ : ι → V →ₗ[ℝ] ℂ) (d : ℕ) : Submodule ℂ (V → ℂ) :=
  LinearMap.range (polyExpCombination ℓ d)

/-- `polyExpSpace ℓ d` is finite-dimensional when `V` is. -/
theorem finiteDimensional_polyExpSpace [FiniteDimensional ℝ V] (ℓ : ι → V →ₗ[ℝ] ℂ) (d : ℕ) :
    FiniteDimensional ℂ (polyExpSpace ℓ d) := by
  have := finiteDimensional_polynomialFunctions (V := V) d
  exact LinearMap.finiteDimensional_range _

/-- A function in `polyExpSpace ℓ d` lies in `PE_{≤ |ι| (d + 1)}` with exponents among the `ℓ_i`. -/
theorem isPolyExpWithin_of_mem_polyExpSpace {ℓ : ι → V →ₗ[ℝ] ℂ} {d : ℕ} {f : V → ℂ}
    (hf : f ∈ polyExpSpace ℓ d) :
    IsPolyExpWithin (Set.range ℓ) (Fintype.card ι * (d + 1)) f := by
  obtain ⟨P, rfl⟩ := hf
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => ℓ (e.symm k), fun _ => d, fun k => (P (e.symm k) : V → ℂ),
    fun k => ⟨_, rfl⟩, fun k => (P (e.symm k)).2, by simp, fun v => ?_⟩
  rw [polyExpCombination_apply]
  exact (Fintype.sum_equiv e.symm (fun k => (P (e.symm k) : V → ℂ) v *
    Complex.exp (ℓ (e.symm k) v)) _ fun k => rfl).symm

/-- A function in `PE_{≤ l}(A)` with `A` among the `ℓ_i` and `l ≤ d + 1` lies in
`polyExpSpace ℓ d`: every polynomial of the presentation has degree at most `l − 1 ≤ d`. -/
theorem mem_polyExpSpace_of_isPolyExpWithin {ℓ : ι → V →ₗ[ℝ] ℂ} {d : ℕ} {A : Set (V →ₗ[ℝ] ℂ)}
    {l : ℕ} {f : V → ℂ} (hA : A ⊆ Set.range ℓ) (hf : IsPolyExpWithin A l f) (hl : l ≤ d + 1) :
    f ∈ polyExpSpace ℓ d := by
  classical
  obtain ⟨m, lam, dk, P, hlam, hP, hd, hfv⟩ := hf
  have hidx : ∀ k, ∃ i, ℓ i = lam k := fun k => hA (hlam k)
  choose idx hidx using hidx
  have hdeg : ∀ k, dk k ≤ d := by
    intro k
    have h1 : dk k + 1 ≤ ∑ j, (dk j + 1) :=
      Finset.single_le_sum (f := fun j => dk j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hterm : ∀ k, (fun v => P k v * Complex.exp (lam k v)) ∈ polyExpSpace ℓ d := by
    intro k
    refine ⟨Pi.single (idx k) ⟨P k, polynomialFunctions_mono (hdeg k) (hP k)⟩, ?_⟩
    funext v
    rw [polyExpCombination_apply, Finset.sum_eq_single (idx k)]
    · simp [hidx k]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hf : f = ∑ k, (fun v => P k v * Complex.exp (lam k v)) := by
    funext v
    rw [hfv v, Finset.sum_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun k _ => hterm k

end Langlands.Analysis

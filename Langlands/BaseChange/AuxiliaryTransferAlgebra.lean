import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.CyclicInductionResultant
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Algebra.SeparableTensorProof
import Langlands.Algebra.ReducedNormSubfield
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebra of the second transfer factor

For a cyclic extension `E/F` of degree `d` with generator `σ`:

* over `E`, the characteristic polynomial of the restriction of scalars of `A ∈ M_m(E)` is
  the product of the characteristic polynomials of the conjugates `σ^i(A)`, `0 ≤ i < d`
  (`charpoly_restrictionMatrixAlgHom`);
* the resultants `r(x, y)` of characteristic polynomials satisfy
  `r(σx, σy) = σ r(x, y)` and `r(x, y) = (-1)^{m²} r(y, x)`;
* `σ Δ̃(γ) = (-1)^{m(d-1)} Δ̃(γ)` for the product `Δ̃(γ) = cyclicResultantProduct σ d γ`
  of Henniart–Herb §3.2 (printed p. 139), so that `e₀ Δ̃(γ)` lies in `F` when
  `σ e₀ = (-1)^{m(d-1)} e₀` (`exists_algebraMap_eq_mul_cyclicResultantProduct`).
-/

noncomputable section

namespace Langlands.BaseChange.AuxiliaryTransfer

open Matrix Langlands.JacquetLanglands
open scoped TensorProduct

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

theorem cyclicEmbeddings_apply (h : IsCyclicAlgebra σ d) (i : Fin d) :
    cyclicEmbeddings h i = σ ^ (i : ℕ) :=
  rfl

/-! ### Resultants -/

theorem cyclicResultantProduct_eq (γ : GeneralLinear m E) :
    cyclicResultantProduct σ d γ = orderedPairProduct (fun i j : Fin d =>
      charpolyResultant (entrywiseAut (σ ^ (i : ℕ)) m γ) (entrywiseAut (σ ^ (j : ℕ)) m γ)) :=
  rfl

/-- **Galois descent.** If `σ e₀ = (-1)^{m(d-1)} e₀`, `e₀ ≠ 0` and `Δ̃(γ) ≠ 0`, then
`e₀ Δ̃(γ)` is a nonzero element of `F`. -/
theorem exists_algebraMap_eq_mul_cyclicResultantProduct (hσ : IsCyclicAlgebra σ d)
    (γ : GeneralLinear m E) (hz : cyclicResultantProduct σ d γ ≠ 0)
    {e : E} (he₀ : e ≠ 0) (he : σ e = (-1) ^ (m * (d - 1)) * e) :
    ∃ a : Fˣ, algebraMap F E (a : F) = e * cyclicResultantProduct σ d γ := by
  let z := cyclicResultantProduct σ d γ
  let s := (-1 : E) ^ (m * (d - 1))
  have hs : s ^ 2 = 1 := by
    change ((-1 : E) ^ (m * (d - 1))) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm (m * (d - 1)) 2, pow_mul, neg_one_sq, one_pow]
  have hfixed : σ (e * z) = e * z := by
    rw [map_mul, he, cyclicResultantProduct_map_generator hσ γ]
    change (s * e) * (s * z) = e * z
    calc (s * e) * (s * z) = s ^ 2 * (e * z) := by ring
      _ = _ := by rw [hs, one_mul]
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 (e * z) hfixed
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact mul_ne_zero he₀ hz ha.symm
  exact ⟨Units.mk0 a ha₀, ha⟩

end Langlands.BaseChange.AuxiliaryTransfer

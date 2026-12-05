import Langlands.Representation.Plancherel.RationalUnramifiedScalarCancellation
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies

/-! # Continuity of polynomial operator families on tensor products -/

noncomputable section

open Topology
open scoped NNReal TensorProduct

namespace Langlands.Plancherel

universe uG uI

namespace UnramifiedOperatorFamily

variable {L : Type uG} [Group L] [TopologicalSpace L]
  {I : Type uI} {ν : I → (L →* ℝ≥0ˣ)}
  {V₀ V₁ W₀ W₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
  {Z : Type*} [TopologicalSpace Z]

/-- A linear functional of a polynomial family, along a continuous path of parameters, is
continuous. -/
theorem continuous_linear_polynomialOn {f : ↥(Set.univ : Set (unramifiedCharacters ν)) → V₀}
    (hf : IsPolynomialOn Set.univ f) (Λ : V₀ →ₗ[ℂ] ℂ) {y : Z → unramifiedCharacters ν}
    (hy : Continuous y) :
    Continuous (fun z => Λ (f ⟨y z, Set.mem_univ _⟩)) := by
  obtain ⟨n, b, v, hv⟩ := hf
  have hfun : (fun z => Λ (f ⟨y z, Set.mem_univ _⟩)) =
      fun z => ∑ i, (b i).val (y z) * Λ (v i) := by
    funext z
    rw [hv ⟨y z, Set.mem_univ _⟩, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [hfun]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_unramifiedRegularFunction ν (b i)).comp hy).mul continuous_const

/-- **Continuity of a tensor product of polynomial operator families.** Let `N₀` and `N₁` be
polynomial operator families and `Λ` a linear functional on the tensor product of their
targets. Along continuous parameter paths `y` and `y'`, the value of `Λ` on
`(N₀(y) ⊗ N₁(y')) t` is continuous, for every fixed tensor `t`. -/
theorem continuous_tensorMap_polynomial
    (N₀ : unramifiedCharacters ν → V₀ →ₗ[ℂ] V₁)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun x => N₀ x.val))
    (N₁ : unramifiedCharacters ν → W₀ →ₗ[ℂ] W₁)
    (hN₁ : IsPolynomialOperatorOn Set.univ (fun x => N₁ x.val))
    (Λ : V₁ ⊗[ℂ] W₁ →ₗ[ℂ] ℂ) {y y' : Z → unramifiedCharacters ν}
    (hy : Continuous y) (hy' : Continuous y') (t : V₀ ⊗[ℂ] W₀) :
    Continuous (fun z => Λ (TensorProduct.map (N₀ (y z)) (N₁ (y' z)) t)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
      refine (ha.add hb).congr fun z => ?_
      simp only [map_add, Pi.add_apply]
  | tmul a b =>
      obtain ⟨n, r, u, hu⟩ := hN₀ a
      obtain ⟨n', r', u', hu'⟩ := hN₁ b
      have hfun : (fun z => Λ (TensorProduct.map (N₀ (y z)) (N₁ (y' z)) (a ⊗ₜ[ℂ] b))) =
          fun z => ∑ i, ∑ j, (r i).val (y z) * (r' j).val (y' z) * Λ (u i ⊗ₜ[ℂ] u' j) := by
        funext z
        have h0 : N₀ (y z) a = ∑ i, (r i).val (y z) • u i := hu ⟨y z, Set.mem_univ _⟩
        have h1 : N₁ (y' z) b = ∑ j, (r' j).val (y' z) • u' j := hu' ⟨y' z, Set.mem_univ _⟩
        rw [TensorProduct.map_tmul, h0, h1, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul]
      rw [hfun]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((continuous_unramifiedRegularFunction ν (r i)).comp hy).mul
          ((continuous_unramifiedRegularFunction ν (r' j)).comp hy')).mul continuous_const

/-- The same continuity along a finite family `Σ fᵢ(z) tᵢ` with continuous coefficients. -/
theorem continuous_tensorMap_polynomial_sum
    (N₀ : unramifiedCharacters ν → V₀ →ₗ[ℂ] V₁)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun x => N₀ x.val))
    (N₁ : unramifiedCharacters ν → W₀ →ₗ[ℂ] W₁)
    (hN₁ : IsPolynomialOperatorOn Set.univ (fun x => N₁ x.val))
    (Λ : V₁ ⊗[ℂ] W₁ →ₗ[ℂ] ℂ) {y y' : Z → unramifiedCharacters ν}
    (hy : Continuous y) (hy' : Continuous y') {n : ℕ} (f : Fin n → Z → ℂ)
    (hf : ∀ i, Continuous (f i)) (t : Fin n → V₀ ⊗[ℂ] W₀) :
    Continuous (fun z => Λ (TensorProduct.map (N₀ (y z)) (N₁ (y' z)) (∑ i, f i z • t i))) := by
  have hfun : (fun z => Λ (TensorProduct.map (N₀ (y z)) (N₁ (y' z)) (∑ i, f i z • t i))) =
      fun z => ∑ i, f i z * Λ (TensorProduct.map (N₀ (y z)) (N₁ (y' z)) (t i)) := by
    funext z
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [hfun]
  exact continuous_finsetSum _ fun i _ =>
    (hf i).mul (continuous_tensorMap_polynomial N₀ hN₀ N₁ hN₁ Λ hy hy' (t i))

end UnramifiedOperatorFamily

end Langlands.Plancherel

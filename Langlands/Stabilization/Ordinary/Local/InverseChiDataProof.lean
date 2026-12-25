import Langlands.Stabilization.Ordinary.Local.InverseChiData
import Mathlib.Topology.Algebra.Group.Units

/-! # Inverting the product over root orbits -/

open Langlands.Endoscopy.TransferFactor

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- Inversion preserves all χ-data conditions and inverts the second factor. -/
theorem inverseChiData : InverseChiDataStatement.{u, v, w} := by
  classical
  intro F K _ _ _ _ X _ ρ R RH hR χ hχ hcont
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun α hα => (hcont α hα).inv, ?_⟩
  · intro α hα x hx y hy
    simp only [Pi.inv_apply, hχ.map_mul α hα x hx y hy, mul_inv]
  · intro σ α hα x hx
    simp only [Pi.inv_apply, hχ.galois σ α hα x hx]
  · intro α hα x hx
    simp only [Pi.inv_apply, hχ.neg α hα x hx]
  · intro α hα hsym x hx
    simp only [Pi.inv_apply, hχ.quadratic α hα hsym x hx]
    split <;> simp
  intro a γ
  have hinv : deltaII ρ R RH a χ⁻¹ γ = (deltaII ρ R RH a χ γ)⁻¹ := by
    unfold deltaII
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun O _ => ?_
    by_cases h : rootArgument a γ O.out = 0 <;> simp [chiValue, h]
  refine ⟨hinv, fun hreg => ?_⟩
  rw [hinv]
  apply mul_inv_cancel₀
  unfold deltaII
  apply Finset.prod_ne_zero_iff.mpr
  intro O hO
  obtain ⟨α, hα, he⟩ := Finset.mem_image.mp hO
  have hout : Quotient.mk (orbitSetoid ρ) O.out = Quotient.mk (orbitSetoid ρ) α :=
    (Quotient.out_eq O).trans he.symm
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[F] K, ρ σ α = O.out := Quotient.exact hout
  have hr : O.out ∈ R := hσ ▸ hR.galois_mem σ α (Finset.mem_sdiff.mp hα).1
  have hn : rootArgument a γ O.out ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hreg _ hr)) (a _).ne_zero
  rw [chiValue, dite_eq_right hn]
  exact Units.ne_zero _

end Langlands.Stabilization.Ordinary.Local

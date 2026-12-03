import Langlands.Representation.Archimedean.EquivariantWignerProof
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCochainStatement
import Langlands.Shimura.Unitary.HarrisDistinguishedCasimirStatement
import Langlands.Shimura.Unitary.HarrisScalarAtDistinguished

/-! # The distinguished Casimir comparison for the Harris pair -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

private theorem harrisAd_distinguished (g : HarrisRealGroup n I d) (X : sl (Fin n) ℂ) :
    harrisAd n I d g (harrisDistinguishedLie d X) =
      harrisDistinguishedLie d
        (slConj (harrisMatrixAt d g) ↑(harrisMatrixAt d g)⁻¹ (harrisMatrixAt d g).inv_val X) := by
  apply HarrisLieAlgebra.ext
  · rw [harrisAd_apply]
    change (1 : ℂ) * 0 * 1 = 0
    simp
  · funext j
    simp only [matrices_harrisAd, harrisDistinguishedLie_matrices, Pi.mul_apply]
    by_cases hj : j = d
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, val_slConj]
      rfl
    · simp [Pi.single_eq_of_ne hj]

/-- The irreducible Harris module and the twist have the same distinguished Casimir if
there is a nonzero class of group-relative cohomology. -/
theorem harrisDistinguishedCasimir : HarrisDistinguishedCasimirStatement := by
  intro n I _ d V W _ _ _ _ ρ π τ σ hGK hirr hτ c hσ i hcoh
  let P := harrisPair n I d
  let f := harrisDistinguishedLie (n := n) d
  let a := fun j => f (slCasimirLeft ℂ (Fin n) j)
  let b := fun j => f (slCasimirRight ℂ (Fin n) j)
  let liftTensor := TensorProduct.map f.toLinearMap f.toLinearMap
  have hsym : ∑ j, a j ⊗ₜ[ℂ] b j = ∑ j, b j ⊗ₜ[ℂ] a j := by
    have H := congrArg liftTensor (sum_slCasimir_tmul_symm (𝕜 := ℂ) (m := Fin n))
    simpa only [liftTensor, map_sum, TensorProduct.map_tmul, LieHom.coe_toLinearMap] using H
  have hinv (X : HarrisLieAlgebra n I) : ∑ j, (⁅X, a j⁆ ⊗ₜ[ℂ] b j + a j ⊗ₜ[ℂ] ⁅X, b j⁆) = 0 := by
    have H := congrArg liftTensor (sum_slCasimir_lie_tmul (slProjection ℂ (Fin n) (X.matrices d)))
    simpa only [liftTensor, map_sum, map_add, map_zero, TensorProduct.map_tmul,
      LieHom.coe_toLinearMap, ← lie_harrisDistinguishedLie, a, b, f] using H
  have hgroup (k : harrisKInfinity n I d) :
      ∑ j, P.ad k (a j) ⊗ₜ[ℂ] P.ad k (b j) = ∑ j, a j ⊗ₜ[ℂ] b j := by
    let u := harrisMatrixAt d (k : HarrisRealGroup n I d)
    have H := congrArg liftTensor (sum_slConj_slCasimir_tmul (↑u) (↑u⁻¹) u.inv_val)
    change ∑ j, harrisAd n I d k (a j) ⊗ₜ[ℂ] harrisAd n I d k (b j) = ∑ j, a j ⊗ₜ[ℂ] b j
    simp only [liftTensor, map_sum, TensorProduct.map_tmul, LieHom.coe_toLinearMap] at H
    simpa only [a, b, f, harrisAd_distinguished] using H
  have hcov := hGK.2.2.2
  have hΩgroup (k : harrisKInfinity n I d) (v : V) :
      ρ k (casimirOperator a b π v) = casimirOperator a b π (ρ k v) := by
    have H := sum_bilinear_eq_of_sum_tmul_eq
      ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ π.toLinearMap π.toLinearMap) (hgroup k)
    have He := LinearMap.congr_fun H (ρ k v)
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LieHom.coe_toLinearMap, Module.End.mul_apply] at He
    simpa only [casimirOperator_apply, map_sum, hcov] using He
  let D := casimirOperator a b π - c • (1 : Module.End ℂ V)
  have hρD (k : harrisKInfinity n I d) (v : V) : ρ k (D v) = D (ρ k v) := by
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, hΩgroup]
  have hπD (X : HarrisLieAlgebra n I) (v : V) : π X (D v) = D (π X v) := by
    have H := LinearMap.congr_fun (casimirOperator_commute hinv π X) v
    simp only [Module.End.mul_apply] at H
    simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, H]
  rcases eq_zero_or_bijective_of_commute hirr D hρD hπD with hD | hD
  · exact sub_eq_zero.mp hD
  · have hBij := bijective_casimirDifference a b π σ (c := c) hσ hD
    have hzero := equivariantWigner P ρ (τ.comp (harrisKInfinity n I d).subtype) π σ hcov hτ
      a b hsym hinv hgroup hBij i
    exact ((not_nontrivial_iff_subsingleton.mpr hzero) hcoh).elim

end Langlands.Shimura

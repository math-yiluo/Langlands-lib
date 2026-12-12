import Langlands.Representation.Archimedean.EquivariantWignerProof
import Langlands.Representation.RealReductive.LefschetzCasimirVanishingStatement
import Langlands.Representation.RealReductive.TraceCasimirTensorProof

/-! # Proof of Casimir vanishing of the twisted Euler–Poincaré number -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lefschetzCasimirVanishing : LefschetzCasimirVanishingStatement.{u, v, w, w₂} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R N Y s hY V _ _ F _ _ ρ dπ τ dF hρ hτ c hc hs L A e he
  let a : Fin N → R.complexLieAlgebra := fun i => (1 : ℂ) ⊗ₜ[ℝ] Y i
  let b : Fin N → R.complexLieAlgebra := fun i => (s i : ℂ) • a i
  have ⟨hπ, hF⟩ :
      casimirOperator a b dπ = UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) ∧
      casimirOperator a b dF = UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s) := by
    constructor <;> simp only [R.lift_casimir, casimirOperator, b, map_smul, mul_smul_comm, a]
  let D : Module.End ℂ F := algebraMap ℂ (Module.End ℂ F) c -
    UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s)
  have hD : Function.Bijective D := Module.End.isUnit_iff D |>.mp (spectrum.notMem_iff.mp hs)
  have hDiff : casimirDifference a b dπ dF = D.lTensor V := by
    rw [casimirDifference, hπ, hF, hc]
    apply TensorProduct.ext'
    intro x y
    simp only [D, LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hbij : Function.Bijective (casimirDifference a b dπ dF) := by
    rw [hDiff]
    exact ((LinearEquiv.ofBijective D hD).lTensor V).bijective
  obtain ⟨hsymm, hLie, hK⟩ := traceCasimirTensor R Y s hY
  have hcoh := equivariantWigner R.harishChandraPair ρ τ dπ dF hρ hτ a b hsymm hLie hK hbij
  obtain ⟨T, _, rfl⟩ := he
  apply Finset.sum_eq_zero
  intro q _
  have : Subsingleton (R.cohomologyWithCoefficients ρ dπ τ dF q) := hcoh q
  rw [Subsingleton.elim (T q) 0, map_zero, mul_zero]

end Langlands.RealReductive

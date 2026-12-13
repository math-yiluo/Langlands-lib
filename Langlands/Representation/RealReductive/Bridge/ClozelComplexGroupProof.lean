import Langlands.Representation.RealReductive.Bridge.ClozelComplexGroupStatement
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Shimura.Unitary.DefinitePositivity

noncomputable section
namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.LinearLieGroup
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

private def fullGroup (n : ℕ) : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n) where
  dagger := piConjTranspose n Unit
  dagger_isPositive := piConjTranspose_isPositive n Unit
  toUnits := MonoidHom.id _
  isEmbedding := Topology.IsEmbedding.id
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr ⟨u.1, rfl⟩
  dagger_mem_range g := ⟨(piConjTranspose n Unit).units g, rfl⟩

set_option maxHeartbeats 600000 in
theorem clozelComplexGroup : ClozelComplexGroupStatement := by
  intro n p σ hσ
  let R := fullGroup n
  have hR : ∀ g, R.toUnits g = g := fun _ => rfl
  have hc (X : MatrixAlgebra n) : compactInvolution n X = star X := by
    funext i
    exact signatureAdjoint_self_apply n _
  have hd (X : MatrixAlgebra n) : R.dagger X = compactInvolution n X := by
    rw [hc]
    exact piConjTranspose_apply n Unit X
  have hK : R.maximalCompact = (compactInvolution n).unitary := by
    ext g
    rw [R.mem_maximalCompact_iff_dagger_mul_self, hR, hd, AlgebraInvolution.mem_unitary_iff]
    change ((↑((compactInvolution n).units g * g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n)) ↔
      ((↑(g * (compactInvolution n).units g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n))
    rw [← Units.ext_iff, ← Units.ext_iff, mul_eq_one_comm]
  refine ⟨R, hR, hd, hK, ?_, ?_⟩
  · intro k hk
    rw [hK] at hk ⊢
    have hi := (compactInvolution n).unitary.inv_mem hk
    rw [AlgebraInvolution.mem_unitary_iff, hc] at hi
    rw [AlgebraInvolution.mem_unitary_iff, hc]
    change σ (↑k⁻¹ : MatrixAlgebra n) * star (σ (↑k⁻¹ : MatrixAlgebra n)) = 1
    rw [← signatureForm_star (signatureMatrix_star n p) hσ, ← σ.apply_mul, mul_eq_one_comm.mp hi,
      σ.apply_one]
  · let := moduleNormedRing (MatrixAlgebra n)
    let := moduleNormedAlgebra (MatrixAlgebra n)
    have := moduleNormedRing_completeSpace (MatrixAlgebra n)
    have hall (X : MatrixAlgebra n) : X ∈ R.lieAlgebra :=
      R.mem_lieAlgebra.mpr fun t => ⟨expUnit (MatrixAlgebra n) (t • X), by rw [hR, coe_expUnit]⟩
    let d : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
      ((-σ.linear).comp R.lieAlgebra.toSubmodule.subtype).codRestrict
        R.lieAlgebra.toSubmodule (fun _ => hall _)
    refine ⟨d.baseChange ℂ, ?_⟩
    intro X Y hY
    have e : d X = Y := Subtype.ext hY.symm
    rw [LinearMap.baseChange_tmul, e]

end Langlands.RealReductive.Bridge

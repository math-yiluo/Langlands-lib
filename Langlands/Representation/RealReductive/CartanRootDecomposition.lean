import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.LieAlgebraJordan
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Joint eigenspaces of a real Cartan subalgebra -/

noncomputable section

open scoped TensorProduct
open Langlands.HarmonicAnalysis.UnitConjugation

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The complex adjoint endomorphism of an element of the real Cartan subalgebra. -/
def cartanAdjointEndomorphism (X : 𝔱) : Module.End ℂ R.complexLieAlgebra :=
  LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))

/-- The adjoint endomorphism of a real Cartan element is semisimple after complexification. -/
theorem isSemisimple_cartanAdjoint (h𝔱 : R.IsCartanSubalgebra 𝔱) (X : 𝔱) :
    (R.cartanAdjointEndomorphism X).IsSemisimple := by
  let a : Module.End ℝ A := adjointEndomorphism ℝ (X : A)
  have ha : a.IsSemisimple :=
    isSemisimple_adjointEndomorphism (R.isSemisimple_lmul_of_mem_cartan h𝔱 X.property)
  have h𝔤 : ∀ Y ∈ R.lieAlgebra.toSubmodule, a Y ∈ R.lieAlgebra.toSubmodule := by
    intro Y hY
    exact (⁅(X : R.lieAlgebra), (⟨Y, hY⟩ : R.lieAlgebra)⁆).property
  let b := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  have hb : b.IsSemisimple := by
    have he : a.restrict h𝔤 = b := by
      ext Y
      rfl
    exact he ▸ ha.restrict (show R.lieAlgebra.toSubmodule ∈ a.invtSubmodule from h𝔤)
  have hbase : Module.End.baseChangeHom ℝ ℂ R.lieAlgebra b = R.cartanAdjointEndomorphism X := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c Y
    change c ⊗ₜ[ℝ] b Y = ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), c ⊗ₜ[ℝ] Y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  let p := minpoly ℝ b
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hb.minpoly_squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hp.map (f := algebraMap ℝ ℂ)).squarefree ?_
  let f := Module.End.baseChangeHom ℝ ℂ R.lieAlgebra
  have hf : (algebraMap ℂ (Module.End ℂ R.complexLieAlgebra)).comp (algebraMap ℝ ℂ) =
      f.toRingHom.comp (algebraMap ℝ (Module.End ℝ R.lieAlgebra)) := by
    rw [← IsScalarTower.algebraMap_eq ℝ ℂ (Module.End ℂ R.complexLieAlgebra)]
    exact f.comp_algebraMap.symm
  rw [← hbase]
  change Polynomial.aeval (f.toRingHom b) (p.map (algebraMap ℝ ℂ)) = 0
  rw [← Polynomial.map_aeval_eq_aeval_map hf, show p = minpoly ℝ b from rfl, minpoly.aeval, map_zero]

private theorem cartanAdjoint_commute (h𝔱 : R.IsCartanSubalgebra 𝔱) (X Y : 𝔱) :
    Commute (R.cartanAdjointEndomorphism X) (R.cartanAdjointEndomorphism Y) := by
  let : IsLieAbelian 𝔱 := R.isLieAbelian_of_isCartanSubalgebra h𝔱
  apply sub_eq_zero.mp
  change ⁅LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)),
    LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))⁆ = 0
  rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, ← LieSubalgebra.coe_bracket,
    trivial_lie_zero 𝔱 𝔱 X Y]
  simp

/-- The ordinary joint root spaces, including the zero weight, span the complex Lie algebra. -/
theorem iSup_cartanRootSpace_eq_top (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    (⨆ α : 𝔱 →ₗ[ℝ] ℂ, R.cartanRootSpace 𝔱 α) = ⊤ := by
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo R.cartanAdjointEndomorphism
    (fun X Y c => Module.End.mapsTo_maxGenEigenspace_of_comm (R.cartanAdjoint_commute h𝔱 Y X) c)
    (fun X => Module.End.iSup_maxGenEigenspace_eq_top (R.cartanAdjointEndomorphism X))
  simp_rw [Module.End.IsFinitelySemisimple.maxGenEigenspace_eq_eigenspace
    (R.isSemisimple_cartanAdjoint h𝔱 _).isFinitelySemisimple] at htop
  rw [eq_top_iff, ← htop]
  refine iSup_le fun α Z hZ => ?_
  by_cases h0 : Z = 0
  · exact h0.symm ▸ Submodule.zero_mem _
  have he (X : 𝔱) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Z⁆ = α X • Z :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hZ X)
  let β : 𝔱 →ₗ[ℝ] ℂ :=
    { toFun := α
      map_add' := fun X Y => smul_left_injective ℂ h0 <| by
        change α (X + Y) • Z = (α X + α Y) • Z
        rw [← he (X + Y), add_smul, ← he X, ← he Y]
        change ⁅(1 : ℂ) ⊗ₜ[ℝ] ((X : R.lieAlgebra) + (Y : R.lieAlgebra)), Z⁆ = _
        rw [TensorProduct.tmul_add, add_lie]
      map_smul' := fun r X => smul_left_injective ℂ h0 <| by
        change α (r • X) • Z = (r • α X) • Z
        rw [← he (r • X), smul_assoc, ← he X]
        change ⁅(1 : ℂ) ⊗ₜ[ℝ] (r • (X : R.lieAlgebra)), Z⁆ =
          r • ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Z⁆
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ r
          ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)), smul_lie, IsScalarTower.algebraMap_smul] }
  exact (le_iSup (fun β : 𝔱 →ₗ[ℝ] ℂ => R.cartanRootSpace 𝔱 β) β)
    ((R.mem_cartanRootSpace 𝔱).mpr he)

end Langlands.RealReductive.RealReductiveGroup

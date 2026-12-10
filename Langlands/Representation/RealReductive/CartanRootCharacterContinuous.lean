import Langlands.Representation.RealReductive.CartanRootCharacterDuality

/-!
# Continuity of the root characters `ξ_α`

For a linear real reductive group `R`, a Lie subalgebra `𝔥` of `𝔤` and an `ℝ`-linear
`α : 𝔥 → ℂ`, the root character `ξ_α : H → ℂˣ`, `ξ_α(h) = det(Ad(h)|_{𝔤_α})`, is continuous
on the Cartan subgroup `H` of `𝔥` (`continuous_cartanRootCharacter`).

The proof writes `ξ_α(h)` as the determinant of the matrix of `Ad(h)|_{𝔤_α}` in a basis of the
root space `𝔤_α`. The matrix entries are `φ(Ad(h) X)` for `ℂ`-linear functionals `φ` on `𝔤_ℂ`
(the coordinate functionals of the basis, extended to `𝔤_ℂ`), and `g ↦ φ(Ad(g) X)` is
continuous: writing `X = 1 ⊗ A + i ⊗ B` with `A, B ∈ 𝔤`, it is a combination of the maps
`g ↦ ψ(g A g⁻¹)` for real-linear functionals `ψ` on the finite-dimensional algebra `𝔸`, which
are continuous since `G → 𝔸ˣ` is continuous.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- `g ↦ ψ(Ad(g) A)` is continuous for every `ℝ`-linear `ψ : 𝔤 → ℂ` and every `A ∈ 𝔤`. -/
theorem continuous_apply_adjoint (ψ : R.lieAlgebra →ₗ[ℝ] ℂ) (A : R.lieAlgebra) :
    Continuous fun g : G => ψ (R.adjoint g A) := by
  have := IsModuleTopology.isTopologicalRing ℝ 𝔸
  let ψ₀ : R.lieAlgebra.toSubmodule →ₗ[ℝ] ℂ :=
    { toFun := fun x => ψ ⟨x, x.2⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun c x => by rw [RingHom.id_apply, ← map_smul]; rfl }
  obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend ψ₀
  have hc : Continuous ψ' := IsModuleTopology.continuous_of_linearMap ψ'
  have hfun : (fun g : G => ψ (R.adjoint g A)) =
      fun g => ψ' (((R.toUnits g : 𝔸ˣ) : 𝔸) * (A : 𝔸) * (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸)) := by
    funext g
    rw [← coe_adjoint_apply]
    exact (LinearMap.congr_fun hψ' ⟨_, (R.adjoint g A).2⟩).symm
  rw [hfun]
  have hu : Continuous fun g : G => R.toUnits g := R.isEmbedding.continuous
  exact hc.comp (((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hu))

/-- `g ↦ φ(Ad(g) X)` is continuous for every `ℂ`-linear `φ : 𝔤_ℂ → ℂ` and every `X ∈ 𝔤_ℂ`. -/
theorem continuous_apply_complexAdjoint (φ : R.complexLieAlgebra →ₗ[ℂ] ℂ)
    (X : R.complexLieAlgebra) : Continuous fun g : G => φ (R.complexAdjoint g X) := by
  obtain ⟨A, B, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  let ψ : R.lieAlgebra →ₗ[ℝ] ℂ :=
    (φ.restrictScalars ℝ) ∘ₗ (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)
  have key : ∀ g : G, φ (R.complexAdjoint g ((1 : ℂ) ⊗ₜ A + Complex.I ⊗ₜ B)) =
      ψ (R.adjoint g A) + Complex.I * ψ (R.adjoint g B) := by
    intro g
    have hI : Complex.I ⊗ₜ[ℝ] (R.adjoint g B) =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] R.adjoint g B) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [map_add, complexAdjoint_tmul, complexAdjoint_tmul, map_add, hI, map_smul, smul_eq_mul]
    rfl
  simp_rw [key]
  exact (R.continuous_apply_adjoint ψ A).add
    (continuous_const.mul (R.continuous_apply_adjoint ψ B))

/-- **The root characters are continuous**: `h ↦ ξ_α(h)` is a continuous map `H → ℂˣ`. -/
theorem continuous_cartanRootCharacter (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (α : 𝔥 →ₗ[ℝ] ℂ) :
    Continuous (R.cartanRootCharacter 𝔥 α) := by
  let b := Module.finBasis ℂ (R.cartanRootSpace 𝔥 α)
  have hval : Continuous fun h : R.cartanSubgroup 𝔥 =>
      ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) := by
    have hdet : (fun h : R.cartanSubgroup 𝔥 => ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ)) =
        fun h => (LinearMap.toMatrix b b (R.cartanRootAction 𝔥 α h)).det := by
      funext h
      rw [LinearMap.det_toMatrix]
      rfl
    rw [hdet]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
    have hentry : (fun h : R.cartanSubgroup 𝔥 =>
        LinearMap.toMatrix b b (R.cartanRootAction 𝔥 α h) i j) =
        fun h : R.cartanSubgroup 𝔥 =>
          φ (R.complexAdjoint ((h : R.zeroGroup) : G) (b j : R.complexLieAlgebra)) := by
      funext h
      rw [LinearMap.toMatrix_apply]
      exact (LinearMap.congr_fun hφ (R.cartanRootAction 𝔥 α h (b j))).symm
    rw [hentry]
    exact (R.continuous_apply_complexAdjoint φ _).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact Units.isEmbedding_val₀.continuous_iff.2 hval

end RealReductiveGroup

end Langlands.RealReductive

import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhood
import Langlands.GroupScheme.Lie.LocalizedSliceImage
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Proof that adjoint translates of a transversal linear slice fill a neighbourhood -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped ValuativeRel GroupScheme.Lie.FieldLie

attribute [local instance] actualDescentLieTop actualDescentLieContinuousAdd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 8192 in
/-- Adjoint translates of a transversal linear slice through `y` fill a neighbourhood of `y`
over a nonarchimedean local field. -/
theorem adjointSlice : AdjointSliceStatement.{u} := by
  intro F _ _ _ _ G _ _ _ _ y V hy hV M hM
  let c := Lie.finiteCoordinates G
  let eL := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  have : FiniteDimensional F (Space G) := LinearEquiv.finiteDimensional eL.symm
  have : Module.Free F V := Module.Free.of_divisionRing F V
  have : Module.Finite F V := FiniteDimensional.finiteDimensional_submodule V
  let m := Module.finrank F V
  let b := Module.finBasis F V
  let B : Matrix (Fin (Module.finrank F (Space G))) (Fin m) F := Matrix.of fun i j => eL (b j) i
  have hBv (t : Fin m → F) : B *ᵥ t = eL (b.equivFun.symm t : V) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let t₀ : Fin m → F := b.equivFun ⟨y, hy⟩
  have hBt₀ : B *ᵥ t₀ = eL y := by
    change B *ᵥ b.equivFun ⟨y, hy⟩ = eL y
    rw [hBv, LinearEquiv.symm_apply_apply]
  have h : ∀ v : Fin (Module.finrank F (Space G)) → F, ∃ (ξ : lieKernel G F) (t' : Fin m → F),
      ρ.tangentMatrix F ξ *ᵥ (B *ᵥ t₀) + B *ᵥ t' = v := by
    intro v
    have hw : eL.symm v ∈ V ⊔ LinearMap.range (LieAlgebra.ad F (Space G) y) := by
      rw [hV]; exact Submodule.mem_top
    obtain ⟨w, hwV, z, hz, hwz⟩ := Submodule.mem_sup.mp hw
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
    refine ⟨Additive.toMul (-x), b.equivFun ⟨w, hwV⟩, ?_⟩
    rw [hBt₀, hBv, LinearEquiv.symm_apply_apply]
    have key : ρ.kernelDifferential F (-x) *ᵥ eL y = eL ⁅-x, y⁆ :=
      Lie.adjointKernelDifferential_mulVec c F (-x) y
    change ρ.kernelDifferential F (-x) *ᵥ eL y + eL w = v
    rw [key, ← map_add]
    apply eL.symm.injective
    rw [LinearEquiv.symm_apply_apply, ← hwz, LieAlgebra.ad_apply, neg_lie, lie_skew y x, add_comm]
  let N : Set (Fin m → F) := {t | eL.symm (B *ᵥ t) ∈ M}
  have hcont : Continuous fun t : Fin m → F => eL.symm (B *ᵥ t) :=
    IsModuleTopology.continuous_of_linearMap (eL.symm.toLinearMap ∘ₗ B.mulVecLin)
  have hN : N ∈ 𝓝 t₀ := by
    have hM' : M ∈ 𝓝 (eL.symm (B *ᵥ t₀)) := by
      rw [hBt₀, LinearEquiv.symm_apply_apply]
      exact hM
    exact hcont.continuousAt.preimage_mem_nhds hM'
  have heL : Continuous eL := IsModuleTopology.continuous_of_linearMap eL.toLinearMap
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  obtain ⟨U, hUo, hU₀, hU⟩ := Lie.exists_open_sliceImage_nhds ρ B t₀ h hN
  have hyU : eL y ∈ U := by
    rw [← hBt₀]
    exact hU₀
  refine Filter.mem_of_superset ((hUo.preimage heL).mem_nhds hyU) ?_
  intro z hz
  obtain ⟨g', t, ht, hgt⟩ := hU (eL z) hz
  refine ⟨(AffineWeil.sectionsCoeffEquiv F G).symm g', ((b.equivFun.symm t : V) : Space G),
    (b.equivFun.symm t).2, ?_, ?_⟩
  · have ht' : eL.symm (B *ᵥ t) ∈ M := ht
    rwa [hBv, LinearEquiv.symm_apply_apply] at ht'
  · apply eL.injective
    have key := Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F) g'
      ((b.equivFun.symm t : V) : Space G)
    change eL (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G
      ((AffineWeil.sectionsCoeffEquiv F G).symm g')) _) = eL z
    rw [MulEquiv.apply_symm_apply, ← hgt, hBv]
    exact key.symm

end Langlands.Endoscopy.Weighted.RationalLie

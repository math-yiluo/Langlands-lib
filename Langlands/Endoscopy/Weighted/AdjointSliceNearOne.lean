import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhood
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.GroupScheme.Lie.SliceImageNearOne
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Adjoint translates of a transversal slice by rational points near the identity

Over a nonarchimedean local field, the adjoint translates `g • v` of the points `v` of a
transversal linear slice through `y`, with `v` in any neighbourhood of `y` and `g` in any
neighbourhood of the identity, fill a neighbourhood of `y`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped ValuativeRel GroupScheme.Lie.FieldLie

attribute [local instance] actualDescentPointTop actualDescentLieTop actualDescentLieContinuousAdd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 8192 in
/-- For a smooth affine group over a nonarchimedean local field, let a linear subspace `V` of the
rational Lie algebra contain `y` and span the Lie algebra together with the range of `ad y`.
Then the adjoint translates `g • v`, with `g` in a given neighbourhood of the identity and `v` a
point of `V` in a given neighbourhood of `y`, fill a neighbourhood of `y`. -/
theorem adjointSlice_nhds_one {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    (y : Space G) (V : Submodule F (Space G)) (hy : y ∈ V)
    (hV : V ⊔ LinearMap.range (LieAlgebra.ad F (Space G) y) = ⊤)
    {M : Set (Space G)} (hM : M ∈ 𝓝 y) {P : Set (rationalPoints G)} (hP : P ∈ 𝓝 1) :
    {z : Space G | ∃ g ∈ P, ∃ v ∈ V, v ∈ M ∧ g • v = z} ∈ 𝓝 y := by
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
  -- The two identifications of base-valued points with rational points agree.
  have hsym (g' : G.affinePoints (CommAlgCat.of (CommRingCat.of F) F)) :
      (AffineWeil.sectionsCoeffEquiv F G).symm g' =
        (rationalPointEquiv F G.X).symm (g' : RingPoint F G.X F) := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_symm_left, rationalPointEquiv_symm_left]
  -- The neighbourhood `P` of the identity, as an open set of base-valued points.
  obtain ⟨P₀, hP₀P, hP₀o, h1P₀⟩ := mem_nhds_iff.mp hP
  let P' : Set (RingPoint F G.X F) := (rationalPointEquiv F G.X).symm ⁻¹' P₀
  have hP'o : IsOpen[schemePointTopology F G.X F] P' := by
    rw [schemePointTopology_eq_affine F G.X F]
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hP₀o
    change IsOpen ((rationalPointEquiv F G.X).symm ⁻¹' ((rationalPointEquiv F G.X) ⁻¹' t))
    rw [Equiv.symm_preimage_preimage]
    exact ht
  have h1P' : (1 : ringTest F F ⟶ G.X) ∈ P' := by
    change (rationalPointEquiv F G.X).symm
      ((1 : G.affinePoints (CommAlgCat.of (CommRingCat.of F) F)) : RingPoint F G.X F) ∈ P₀
    rw [← hsym, map_one]
    exact h1P₀
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  obtain ⟨U, hUo, hU₀, hU⟩ := Lie.exists_open_sliceImage_nhds_of_one_mem ρ B t₀ h hN hP'o h1P'
  have hyU : eL y ∈ U := by
    rw [← hBt₀]
    exact hU₀
  refine Filter.mem_of_superset ((hUo.preimage heL).mem_nhds hyU) ?_
  intro z hz
  obtain ⟨g', t, hg', ht, hgt⟩ := hU (eL z) hz
  refine ⟨(AffineWeil.sectionsCoeffEquiv F G).symm g', ?_,
    ((b.equivFun.symm t : V) : Space G), (b.equivFun.symm t).2, ?_, ?_⟩
  · rw [hsym]
    exact hP₀P hg'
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

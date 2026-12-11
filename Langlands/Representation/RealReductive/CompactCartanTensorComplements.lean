import Langlands.Representation.RealReductive.CompactCartanTensorOccurrence
import Langlands.Representation.RealReductive.CompactLieCompleteReducibility
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Invariant complements for compact Cartan tensor reciprocity -/

noncomputable section

open scoped TensorProduct
open LieAlgebra Langlands.Algebra Langlands.Archimedean

set_option autoImplicit false

universe u v w s t

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
  {W : Type t} [AddCommGroup W] [Module ℂ W]

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

open private mem_complexCartanSubalgebra_of_zeroRoot from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

/-- Every central element of the complexified compact Lie algebra lies in
the image of the complexified compact Cartan. -/
theorem mem_complexCartanInK_of_mem_center (h𝔱 : R.IsCompactCartan 𝔱)
    {z : K} (hz : z ∈ center ℂ K) : z ∈ R.complexCartanInK h𝔱 := by
  have hr : (z : L) ∈ R.rootSpace 𝔱 0 := by
    apply (R.mem_rootSpace 𝔱).mpr
    intro X
    have h := (LieModule.mem_maxTrivSubmodule ℂ K K z).mp hz
      (R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X))
    have h' := congrArg (fun y : K => (y : L)) h
    change ⁅((R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X) : K) : L), (z : L)⁆ = 0 at h'
    rw [R.coe_complexCartanInKEquiv, R.coe_complexCartanOne] at h'
    simpa only [LinearMap.zero_apply, zero_smul] using h'
  exact ⟨⟨(z : L), mem_complexCartanSubalgebra_of_zeroRoot R h𝔱.1 hr⟩, Subtype.ext rfl⟩

private theorem isSemisimple_of_eigenbasis {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] (T : Module.End ℂ E) (b : Module.Basis ι ℂ E)
    (c : ι → ℂ) (hc : ∀ i, T (b i) = c i • b i) : T.IsSemisimple := by
  classical
  let s : Finset ℂ := Finset.univ.image c
  let p := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := p)
  · exact ((Polynomial.separable_prod_X_sub_C_iff' (f := id)).mpr fun _ _ _ _ h => h).squarefree
  · apply b.ext
    intro i
    have he : p.eval (c i) = 0 := by
      change (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).eval (c i) = 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem c (Finset.mem_univ i)) (by simp)
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hc i), he, zero_smul, LinearMap.zero_apply]

private theorem center_action_eq_smul_of_cyclic (d : K →ₗ⁅ℂ⁆ Module.End ℂ W)
    {z : K} (hz : z ∈ center ℂ K) {w : W} {a : ℂ} (hw : d z w = a • w)
    (hcyc : cyclicLieSubmodule d w = ⊤) (x : W) : d z x = a • x := by
  have hcomm (Y : K) (y : W) : d z (d Y y) = d Y (d z y) := by
    have h := congrArg d ((LieModule.mem_maxTrivSubmodule ℂ K K z).mp hz Y)
    rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
    exact DFunLike.congr_fun h.symm y
  obtain ⟨b, hb⟩ := (show x ∈ cyclicLieSubmodule d w from hcyc.symm ▸ Submodule.mem_top)
  change UniversalEnvelopingAlgebra.lift ℂ d b w = x at hb
  rw [← hb, lift_apply_map_of_intertwines d d (d z) hcomm, hw, map_smul]

/-- The compact Lie algebra action on the tensor with the contragredient of
the restricted ambient representation. -/
def compactCartanDualTensorAction (dW : K →ₗ⁅ℂ⁆ Module.End ℂ W)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) : K →ₗ⁅ℂ⁆ Module.End ℂ (W ⊗[ℂ] Module.Dual ℂ F) :=
  tensorLieAction dW (dualLieRepresentation (dF.comp R.kAlgebra.incl))

private theorem isSemisimple_center_dualTensor [FiniteDimensional ℂ W] [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (dW : K →ₗ⁅ℂ⁆ Module.End ℂ W)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) {ν : 𝔱 →ₗ[ℝ] ℂ} {w : W}
    (hw : w ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dW ν)
    (hcyc : cyclicLieSubmodule dW w = ⊤)
    (hspan : (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace dF η) = ⊤)
    (z : K) (hz : z ∈ center ℂ K) :
    (R.compactCartanDualTensorAction dW dF z).IsSemisimple := by
  classical
  let e := R.complexCartanInKEquiv h𝔱
  let Y : H := e.symm ⟨z, R.mem_complexCartanInK_of_mem_center h𝔱 hz⟩
  have hzY : (e Y : K) = z := congrArg Subtype.val (e.apply_symm_apply _)
  have hW (x : W) : dW z x = (R.complexCartanForm ν Y) • x :=
    R.center_action_eq_smul_of_cyclic dW hz
      (hzY ▸ ((R.mem_compactCartanKHighestWeightSpace h𝔱).mp hw).1 Y) hcyc x
  obtain ⟨ι, _, b, wt, hb⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hspan
  let dFK := dF.comp R.kAlgebra.incl
  have hF (i : ι) : dFK z (b i) = (R.complexCartanForm (wt i) Y) • b i := by
    let f := (LinearMap.applyₗ (R := ℂ) (b i)).comp
      (dF.toLinearMap.comp (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
    let g := (LinearMap.toSpanSingleton ℂ F (b i)).comp (R.complexCartanForm (wt i))
    have hfg : f = g := by
      apply R.complexCartan_ext
      intro X
      change dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (b i) =
        R.complexCartanForm (wt i) (R.complexCartanOne X) • b i
      rw [R.complexCartanForm_one]
      exact (R.mem_compactCartanWeightSpace.mp (hb i)) X
    rw [← hzY]
    change dF ((e Y : K) : L) (b i) = _
    rw [R.coe_complexCartanInKEquiv]
    exact DFunLike.congr_fun hfg Y
  have hD (i : ι) : dualLieRepresentation dFK z (b.dualBasis i) =
      -(R.complexCartanForm (wt i) Y) • b.dualBasis i := by
    apply b.ext
    intro j
    rw [dualLieRepresentation_apply, hF, map_smul, LinearMap.smul_apply, neg_smul]
    rw [Module.Basis.dualBasis_apply_self]
    split_ifs with h
    · subst j
      rfl
    · rw [smul_zero, smul_zero]
  let a := Module.finBasis ℂ W
  apply isSemisimple_of_eigenbasis _ (a.tensorProduct b.dualBasis)
    (fun ij => R.complexCartanForm ν Y - R.complexCartanForm (wt ij.2) Y)
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply, compactCartanDualTensorAction, tensorLieAction_tmul, hW, hD,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, sub_eq_add_neg, add_smul]

/-- A compact highest weight occurring in a finite-dimensional compact
representation occurs in the tensor as soon as the bottom-weight relation
with the irreducible first factor holds. -/
theorem compactCartanKHighestWeightSpace_tensor_ne_bot_of_finite [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ W] (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (dV : K →ₗ⁅ℂ⁆ Module.End ℂ V) (hV : IsIrreducibleLieRepresentation dV)
    (dW : K →ₗ⁅ℂ⁆ Module.End ℂ W) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {ν η₀ : 𝔱 →ₗ[ℝ] ℂ} {v : V} {w : W} {f : F}
    (hv₀ : v ≠ 0) (hw₀ : w ≠ 0) (hf₀ : f ≠ 0)
    (hv : v ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dV (ν - η₀))
    (hw : w ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dW ν)
    (hf : f ∈ R.compactCartanWeightSpace dF η₀) (hF : R.HasPositiveRootShiftWeights Δ η₀ dF) :
    R.compactCartanKHighestWeightSpace h𝔱 Δ (tensorLieAction dV (dF.comp R.kAlgebra.incl)) ν ≠ ⊥ := by
  let C := cyclicLieSubmodule dW w
  let dC := HarishChandraPair.restrictLieAction dW C
    (fun Y _ => cyclicLieSubmodule_stable dW w Y)
  let wC : C := ⟨w, mem_cyclicLieSubmodule dW w⟩
  have hwC₀ : wC ≠ 0 := fun h => hw₀ (congrArg Subtype.val h)
  have hwC : wC ∈ R.compactCartanKHighestWeightSpace h𝔱 Δ dC ν := by
    obtain ⟨hweight, hkill⟩ := (R.mem_compactCartanKHighestWeightSpace h𝔱).mp hw
    exact (R.mem_compactCartanKHighestWeightSpace h𝔱).mpr
      ⟨fun Y => Subtype.ext (hweight Y), fun α hα Y hY => Subtype.ext (hkill α hα Y hY)⟩
  have hcyc : cyclicLieSubmodule dC wC = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨b, hb⟩ := x.property
    refine ⟨b, Subtype.ext ?_⟩
    exact (lift_apply_map_of_intertwines dC dW C.subtype (fun _ _ => rfl) b wC).trans hb
  refine R.compactCartanKHighestWeightSpace_tensor_ne_bot h𝔱 hΔ dV hV dC dF
    hv₀ hwC₀ hf₀ hv hwC hf hF ?_
  exact R.exists_kAlgebra_invariant_complement (R.compactCartanDualTensorAction dC dF)
    (R.isSemisimple_center_dualTensor h𝔱 dC dF hwC hcyc hF.1)

end Langlands.RealReductive.RealReductiveGroup

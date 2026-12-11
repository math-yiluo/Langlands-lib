import Langlands.Representation.RealReductive.CompactCartanExteriorWeights
import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Highest weights in a tensor product at a compact Cartan -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

/-- Weight vectors at the compact Cartan killed by each root space from `P`.
Taking `P` to be the positive compact roots gives the highest weight space for
the compact Lie algebra. -/
def compactCartanHighestWeightSpace (P : Set (𝔱 →ₗ[ℝ] ℂ))
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (ν : 𝔱 →ₗ[ℝ] ℂ) : Submodule ℂ V :=
  R.compactCartanWeightSpace d ν ⊓ ⨅ α ∈ P, ⨅ Y : R.rootSpace 𝔱 α, (d Y).ker

theorem mem_compactCartanHighestWeightSpace
    {P : Set (𝔱 →ₗ[ℝ] ℂ)} {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V} :
    x ∈ R.compactCartanHighestWeightSpace P d ν ↔
      x ∈ R.compactCartanWeightSpace d ν ∧
        ∀ α ∈ P, ∀ Y ∈ R.rootSpace 𝔱 α, d Y x = 0 := by
  simp only [compactCartanHighestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, Subtype.forall]

/-- If the simultaneous Cartan weight spaces span a finite-dimensional
module, the module has a finite basis of weight vectors. -/
theorem exists_basis_of_compactCartanWeightSpaces_span
    [FiniteDimensional ℂ F] (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hspan : (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace d η) = ⊤) :
    ∃ (ι : Type s) (_ : Fintype ι) (b : Module.Basis ι ℂ F) (wt : ι → 𝔱 →ₗ[ℝ] ℂ),
      ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i) := by
  classical
  let S : Set F := {x | ∃ η : 𝔱 →ₗ[ℝ] ℂ, x ∈ R.compactCartanWeightSpace d η}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact iSup_le fun η x hx => Submodule.subset_span (show x ∈ S from ⟨η, hx⟩)
  obtain ⟨T, hT, hspanT, hli⟩ := exists_linearIndependent ℂ S
  let _ : Finite T := hli.finite
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hspanT, hS])
  have hb (i : T) : ∃ η : 𝔱 →ₗ[ℝ] ℂ, b i ∈ R.compactCartanWeightSpace d η := by
    change (b i : F) ∈ S
    simpa [b] using hT i.2
  choose wt hwt using hb
  exact ⟨T, Fintype.ofFinite T, b, wt, hwt⟩

/-- The action of a root vector adds its root to a Cartan weight. -/
theorem mem_compactCartanWeightSpace_root_apply
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
    {η α : 𝔱 →ₗ[ℝ] ℂ} {f : F} {Y : R.complexLieAlgebra}
    (hf : f ∈ R.compactCartanWeightSpace d η) (hY : Y ∈ R.rootSpace 𝔱 α) :
    d Y f ∈ R.compactCartanWeightSpace d (η + α) := by
  rw [R.mem_compactCartanWeightSpace] at hf ⊢
  intro X
  let T := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
  have h := congrArg (fun a : Module.End ℂ F => a f) (d.map_lie T Y)
  rw [(R.mem_rootSpace 𝔱).mp hY X, map_smul] at h
  change α X • d Y f = d T (d Y f) - d Y (d T f) at h
  have hfX : d T f = η X • f := hf X
  rw [hfX, map_smul] at h
  rw [eq_sub_iff_add_eq] at h
  rw [LinearMap.add_apply, add_smul, add_comm]
  exact h.symm

section

variable {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ F) (wt : ι → 𝔱 →ₗ[ℝ] ℂ)
  (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
  (hb : ∀ i, b i ∈ R.compactCartanWeightSpace dF (wt i))

include hb in
private theorem weightCoord_cartan (X : 𝔱) (i : ι) (f : F) :
    b.repr (dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f) i = wt i X * b.repr f i := by
  have h : (b.coord i).comp (dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) =
      wt i X • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, (R.mem_compactCartanWeightSpace.mp (hb j)) X, map_smul,
      LinearMap.smul_apply]
    by_cases h : j = i
    · rw [h]
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' h]
  exact LinearMap.congr_fun h f

private theorem tensor_eq_sum_weightCoords (x : V ⊗[ℂ] F) :
    x = ∑ j ∈ (TensorProduct.equivFinsuppOfBasisRight b x).support,
      (TensorProduct.equivFinsuppOfBasisRight b x) j ⊗ₜ[ℂ] b j := by
  simpa only [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] using
    ((TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x).symm

private theorem tensorWeightCoord_action_eq (Y : R.complexLieAlgebra) (x : V ⊗[ℂ] F) (i : ι) :
    let c := TensorProduct.equivFinsuppOfBasisRight b x
    (TensorProduct.equivFinsuppOfBasisRight b (tensorLieAction dV dF Y x)) i =
      dV Y (c i) + ∑ j ∈ c.support, b.repr (dF Y (b j)) i • c j := by
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  change _ = dV Y (c i) + _
  nth_rw 1 [tensor_eq_sum_weightCoords b x]
  simp only [map_sum, Finsupp.finsetSum_apply, tensorLieAction_tmul, map_add,
    Finsupp.add_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    Finset.sum_add_distrib]
  change (∑ j ∈ c.support, b.repr (b j) i • dV Y (c j)) + _ = _
  congr 1
  by_cases hi : i ∈ c.support
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne' hj]
  · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Finsupp.single_eq_of_ne' hji]

include hb in
private theorem tensorWeightCoord_mem_weight {x : V ⊗[ℂ] F} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hx : x ∈ R.compactCartanWeightSpace (tensorLieAction dV dF) ν) (i : ι) :
    (TensorProduct.equivFinsuppOfBasisRight b x) i ∈
      R.compactCartanWeightSpace dV (ν - wt i) := by
  apply R.mem_compactCartanWeightSpace.mpr
  intro X
  let T := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have h := tensorWeightCoord_action_eq R b dV dF T x i
  rw [(R.mem_compactCartanWeightSpace.mp hx) X, map_smul, Finsupp.smul_apply] at h
  have hsum : (∑ j ∈ c.support, b.repr (dF T (b j)) i • c j) = wt i X • c i := by
    dsimp only [T]
    simp_rw [weightCoord_cartan R b wt dF hb X, mul_smul, ← Finset.smul_sum]
    congr 1
    by_cases hi : i ∈ c.support
    · rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne' hj]
    · rw [Finsupp.notMem_support_iff.mp hi]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Finsupp.single_eq_of_ne' hji]
  change ν X • c i = dV T (c i) + (∑ j ∈ c.support, b.repr (dF T (b j)) i • c j) at h
  rw [hsum] at h
  rw [LinearMap.sub_apply, sub_smul, h, add_sub_cancel_right]

include hb in
/-- In a highest weight tensor, a coefficient of minimal second-factor
weight along the chosen chamber element is itself a highest weight vector. -/
theorem tensorWeightCoord_mem_highestWeight
    {P : Set (𝔱 →ₗ[ℝ] ℂ)} (X₀ : 𝔱) (hpos : ∀ α ∈ P, 0 < (α X₀).im)
    {x : V ⊗[ℂ] F} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hx : x ∈ R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν) (i : ι)
    (hmin : ∀ j ∈ (TensorProduct.equivFinsuppOfBasisRight b x).support,
      (wt i X₀).im ≤ (wt j X₀).im) :
    (TensorProduct.equivFinsuppOfBasisRight b x) i ∈
      R.compactCartanHighestWeightSpace P dV (ν - wt i) := by
  obtain ⟨hxw, hxk⟩ := (R.mem_compactCartanHighestWeightSpace).mp hx
  refine (R.mem_compactCartanHighestWeightSpace).mpr
    ⟨tensorWeightCoord_mem_weight R b wt dV dF hb hxw i, ?_⟩
  intro α hα Y hY
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have h := tensorWeightCoord_action_eq R b dV dF Y x i
  rw [hxk α hα Y hY, map_zero, Finsupp.zero_apply] at h
  have hsum : (∑ j ∈ c.support, b.repr (dF Y (b j)) i • c j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hy := R.mem_compactCartanWeightSpace.mp
      (R.mem_compactCartanWeightSpace_root_apply (hb j) hY) X₀
    have heq := weightCoord_cartan R b wt dF hb X₀ i (dF Y (b j))
    rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul] at heq
    have hne : (wt j + α) X₀ ≠ wt i X₀ := by
      intro hweights
      have him := congrArg Complex.im hweights
      rw [LinearMap.add_apply, Complex.add_im] at him
      linarith [hmin j hj, hpos α hα]
    have hz : b.repr (dF Y (b j)) i = 0 := by
      by_contra hn
      exact hne (mul_right_cancel₀ hn heq)
    rw [hz, zero_smul]
  change 0 = dV Y (c i) + (∑ j ∈ c.support, b.repr (dF Y (b j)) i • c j) at h
  simpa only [hsum, add_zero] using h.symm

include hb in
/-- Every highest weight in the tensor product is a highest weight of the
first factor plus a weight of the second factor. -/
theorem exists_highestWeight_add_weight_of_tensor
    {P : Set (𝔱 →ₗ[ℝ] ℂ)} (X₀ : 𝔱) (hpos : ∀ α ∈ P, 0 < (α X₀).im)
    {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hν : R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν ≠ ⊥) :
    ∃ i, R.compactCartanHighestWeightSpace P dV (ν - wt i) ≠ ⊥ := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have hc : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hx0 ((TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.mp h))
  obtain ⟨i, hi, hmin⟩ := c.support.exists_min_image (fun j => (wt j X₀).im) hc
  have hiw := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀ hpos hx i hmin
  exact ⟨i, fun h => (Finsupp.mem_support_iff.mp hi) ((Submodule.mem_bot ℂ).mp (h ▸ hiw))⟩

end

end Langlands.RealReductive.RealReductiveGroup

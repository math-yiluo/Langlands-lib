import Langlands.Global.AdelicUnipotentStrongApproximation
import Langlands.Global.RationalAdelicLattice
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Closures of integral lattices in finite adelic scalar extensions -/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

open AdelicGroupPoints Module

local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ
local notation "diag" => algebraMap ℚ Af

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ

theorem closure_range_intCast_finiteAdeles :
    closure (Set.range (Int.cast : ℤ → Af)) = (Zf : Set Af) := by
  refine le_antisymm
    (closure_minimal (Set.range_subset_iff.mpr fun z => intCast_mem _ z)
      (isCompact_integralFiniteAdeles ℚ).isClosed) ?_
  intro a ha
  rw [mem_closure_iff]
  intro U hU hUa
  obtain ⟨_, ⟨hqU, hqZ⟩, q, rfl⟩ := (mem_closure_iff.mp
    (denseRange_finiteAdeles_algebraMap ℚ a)) (U ∩ (Zf : Set Af))
      (hU.inter (isOpen_integralFiniteAdeles ℚ)) ⟨hUa, ha⟩
  obtain ⟨z, hz⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles hqZ
  exact ⟨diag q, hqU, z, by rw [← hz, map_intCast]⟩

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {ι : Type*} [Fintype ι]

local notation "Vf" => Af ⊗[ℚ] V

private local instance : TopologicalSpace Vf := moduleTopology Af Vf

/-- The finite adelic span of a family with coefficients in the integral finite adeles. -/
def adelicIntegralSpan (b : ι → V) : Set Vf :=
  Fintype.linearCombination Af (fun i => (1 : Af) ⊗ₜ[ℚ] b i) ''
    Set.univ.pi (fun _ : ι => (Zf : Set Af))

theorem closure_intSpan_diagonal (b : ι → V) :
    closure ((fun x : V => (1 : Af) ⊗ₜ[ℚ] x) ''
      (Submodule.span ℤ (Set.range b) : Set V)) = adelicIntegralSpan b := by
  classical
  let box : Set (ι → Af) := Set.univ.pi (fun _ => Set.range (Int.cast : ℤ → Af))
  let f := Fintype.linearCombination Af (fun i => (1 : Af) ⊗ₜ[ℚ] b i)
  let : ContinuousAdd Vf := IsModuleTopology.toContinuousAdd Af Vf
  let : ContinuousSMul Af Vf := IsModuleTopology.toContinuousSMul Af Vf
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  let e := (Module.finBasis ℚ V).baseChange Af |>.equivFun
  let : T2Space Vf := T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  have hbox : closure box = Set.univ.pi (fun _ => (Zf : Set Af)) := by
    simp only [box, closure_pi_set, closure_range_intCast_finiteAdeles]
  have hc : IsClosed (f '' closure box) := by
    rw [hbox]
    exact ((isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ).image hf).isClosed
  have hcomb (c : ι → ℤ) :
      ((1 : Af) ⊗ₜ[ℚ] Fintype.linearCombination ℤ b c) = f (fun i => (c i : Af)) := by
    simp only [f, Fintype.linearCombination_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      Int.cast_smul_eq_zsmul]
  have hs : (fun x : V => (1 : Af) ⊗ₜ[ℚ] x) '' (Submodule.span ℤ (Set.range b) : Set V) =
      f '' box := by
    rw [← Fintype.range_linearCombination]
    ext z
    constructor
    · rintro ⟨x, ⟨c, rfl⟩, rfl⟩
      exact ⟨fun i => (c i : Af), fun i _ => ⟨c i, rfl⟩, (hcomb c).symm⟩
    · rintro ⟨c, hcb, rfl⟩
      choose m hm using fun i => hcb i (Set.mem_univ i)
      have he : c = fun i => (m i : Af) := funext fun i => (hm i).symm
      exact ⟨Fintype.linearCombination ℤ b m, ⟨m, rfl⟩, by rw [he]; exact hcomb m⟩
  rw [hs]
  calc
    closure (f '' box) = f '' closure box :=
      le_antisymm (closure_minimal (Set.image_mono subset_closure) hc)
        (image_closure_subset_closure_image hf)
    _ = adelicIntegralSpan b := by rw [hbox]; rfl

omit [Module.Finite ℚ V] in
theorem adelicIntegralSpan_basis (b : Basis ι ℚ V) :
    adelicIntegralSpan b = {x | ∀ i, (b.baseChange Af).equivFun x i ∈ Zf} := by
  have he (c : ι → Af) :
      Fintype.linearCombination Af (fun i => (1 : Af) ⊗ₜ[ℚ] b i) c =
        (b.baseChange Af).equivFun.symm c := by
    rw [Basis.equivFun_symm_apply]
    simp only [Fintype.linearCombination_apply, Basis.baseChange_apply]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [he, LinearEquiv.apply_symm_apply]
    exact hc i (Set.mem_univ i)
  · intro hx
    exact ⟨(b.baseChange Af).equivFun x, fun i _ => hx i,
      (he _).trans ((b.baseChange Af).equivFun.symm_apply_apply x)⟩

omit [Module.Finite ℚ V] in
theorem diagonal_mem_adelicIntegralSpan_iff (b : Basis ι ℚ V) (x : V) :
    ((1 : Af) ⊗ₜ[ℚ] x) ∈ adelicIntegralSpan b ↔ x ∈ Submodule.span ℤ (Set.range b) := by
  classical
  rw [adelicIntegralSpan_basis]
  simp only [Set.mem_ofPred_eq, Basis.equivFun_apply, Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  rw [← Fintype.range_linearCombination]
  constructor
  · intro hx
    choose c hc using fun i => exists_intCast_eq_of_mem_integralFiniteAdeles (hx i)
    refine ⟨c, ?_⟩
    have he : Fintype.linearCombination ℤ b c = b.equivFun.symm (fun i => (c i : ℚ)) := by
      rw [Basis.equivFun_symm_apply]
      simp only [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
    rw [he, show (fun i => (c i : ℚ)) = b.equivFun x from funext hc, b.equivFun.symm_apply_apply]
  · rintro ⟨c, rfl⟩ i
    have he : Fintype.linearCombination ℤ b c = b.equivFun.symm (fun i => (c i : ℚ)) := by
      rw [Basis.equivFun_symm_apply]
      simp only [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
    rw [he, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, map_intCast]
    exact intCast_mem _ _

omit [Module.Finite ℚ V] in
/-- An adelic linear automorphism transports the integral span of a rational
basis to the integral span of a rational basis. -/
theorem exists_basis_adelicIntegralSpan_image (b : Basis ι ℚ V) (f : Vf ≃ₗ[Af] Vf) :
    ∃ c : Basis ι ℚ V, (f : Vf → Vf) '' adelicIntegralSpan b = adelicIntegralSpan c := by
  classical
  let bA := b.baseChange Af
  let M := LinearMap.toMatrix bA bA f.toLinearMap
  have hf : IsUnit f.toLinearMap :=
    ⟨⟨f.toLinearMap, f.symm.toLinearMap,
      LinearMap.ext f.apply_symm_apply, LinearMap.ext f.symm_apply_apply⟩, rfl⟩
  have hM : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp ((LinearMap.isUnit_toMatrix_iff bA).mpr hf)
  obtain ⟨P, W, hP, hW, hWi, hMW⟩ := exists_rat_mul_integral M hM
  let W' := M⁻¹ * P.map diag
  have hW'W : W' * W = 1 := by
    change (M⁻¹ * P.map diag) * W = 1
    rw [mul_assoc, ← hMW, Matrix.nonsing_inv_mul _ hM]
  have hWdet : IsUnit W.det := isUnit_iff_exists_inv.mpr ⟨W'.det, by
    rw [mul_comm, ← Matrix.det_mul, hW'W, Matrix.det_one]⟩
  have hWW' : W * W' = 1 := by
    have h : W' = W⁻¹ := by
      calc
        W' = W' * (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv _ hWdet, mul_one]
        _ = W⁻¹ := by rw [← mul_assoc, hW'W, one_mul]
    rw [h, Matrix.mul_nonsing_inv _ hWdet]
  let c := b.map (P.toLinearEquiv b hP)
  let cA := c.baseChange Af
  have hPc (i j : ι) : b.repr (c j) i = P i j := by
    change b.repr (Matrix.toLin b b P (b j)) i = P i j
    rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  have hMcoord (x : ι → Af) : bA.equivFun (f (bA.equivFun.symm x)) = M *ᵥ x := by
    change bA.equivFun (f.toLinearMap (bA.equivFun.symm x)) =
      LinearMap.toMatrix bA bA f.toLinearMap *ᵥ x
    simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      (LinearMap.toMatrix_mulVec_repr bA bA f.toLinearMap (bA.equivFun.symm x)).symm
  have hPcoord (x : ι → Af) : bA.equivFun (cA.equivFun.symm x) = P.map diag *ᵥ x := by
    funext i
    rw [Basis.equivFun_symm_apply]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    simp only [bA, cA, Basis.equivFun_apply, Basis.baseChange_apply, Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one, hPc, Matrix.map_apply]
    exact mul_comm _ _
  have hcoord (x : ι → Af) :
      f (bA.equivFun.symm x) = cA.equivFun.symm (W *ᵥ x) := by
    apply bA.equivFun.injective
    rw [hMcoord, hPcoord, Matrix.mulVec_mulVec, hMW]
  have hmem {U : Matrix ι ι Af} (hU : IsIntegral U) {x : ι → Af}
      (hx : ∀ i, x i ∈ Zf) (i : ι) : (U *ᵥ x) i ∈ Zf :=
    Subring.sum_mem _ fun j _ => mul_mem (hU i j) (hx j)
  refine ⟨c, ?_⟩
  rw [adelicIntegralSpan_basis, adelicIntegralSpan_basis]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ∀ i, cA.equivFun (f y) i ∈ Zf
    rw [← bA.equivFun.symm_apply_apply y, hcoord, LinearEquiv.apply_symm_apply]
    exact hmem hW hy
  · intro hx
    let z := W' *ᵥ cA.equivFun x
    refine ⟨bA.equivFun.symm z, ?_, ?_⟩
    · change ∀ i, bA.equivFun (bA.equivFun.symm z) i ∈ Zf
      rw [LinearEquiv.apply_symm_apply]
      exact hmem hWi hx
    · rw [hcoord]
      change cA.equivFun.symm (W *ᵥ (W' *ᵥ cA.equivFun x)) = x
      rw [Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec, LinearEquiv.symm_apply_apply]

end Langlands.Global.RationalLattice

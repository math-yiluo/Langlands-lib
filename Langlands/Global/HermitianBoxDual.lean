import Langlands.Global.HermitianBoxCosets

/-! # A lattice bound for finite Hermitian annihilators -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Module Langlands.Shimura Set NumberField
open Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RationalLattice AdelicGroupPoints

local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ

/-- The kernel of the finite part of the rational standard character. -/
theorem splitCharacter_finite_eq_one (z : Af) : splitCharacter 0 z = 1 ↔ z ∈ Zf := by
  rw [splitCharacter, unitExp_zero, one_mul]
  change adelicCharacter ℚ (finiteToAdeles ℚ z) = 1 ↔ _
  refine ⟨?_, adelicCharacter_finiteToAdeles_of_mem ℚ⟩
  have h := sub_finiteShift_mem ℚ z
  rw [adelicCharacter_finiteToAdeles ℚ z _ h, Algebra.trace_self_apply, unitExp_eq_one_iff]
  rintro ⟨m, hm⟩
  have he : finiteShift ℚ z = -(m : ℚ) := by
    have : (finiteShift ℚ z : ℝ) = -(m : ℝ) := by linarith
    exact_mod_cast this
  rw [he, map_neg, map_intCast] at h
  simpa using add_mem h (neg_mem (intCast_mem _ m))

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "V" => (B × B × B)
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
omit [Module.Finite ℚ B] in
private local instance : IsTopologicalAddGroup Bf := IsModuleTopology.isTopologicalAddGroup Af Bf

omit [Module.Finite ℚ B] in
private theorem integral_smul_mem (N : Submodule ℤ B) (x : B) (hx : x ∈ N) (t : Af) (ht : t ∈ Zf) :
    t • ((1 : Af) ⊗ₜ[ℚ] x) ∈ completedIntegralLattice N := by
  let f : Af → Bf := fun z => z • ((1 : Af) ⊗ₜ[ℚ] x)
  let : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
  have hf : Continuous f := continuous_id'.smul (continuous_const (y := ((1 : Af) ⊗ₜ[ℚ] x)))
  rw [← SetLike.mem_coe, ← closure_range_intCast_finiteAdeles] at ht
  apply closure_minimal (s := range (Int.cast : ℤ → Af))
    (t := f ⁻¹' (completedIntegralLattice N : Set Bf)) _
    ((AddSubgroup.isClosed_topologicalClosure _).preimage hf) ht
  rintro _ ⟨m, rfl⟩
  change (m : Af) • ((1 : Af) ⊗ₜ[ℚ] x) ∈ completedIntegralLattice N
  rw [Int.cast_smul_eq_zsmul]
  exact (completedIntegralLattice N).zsmul_mem (subset_closure ⟨x, hx, rfl⟩) m

variable {ι : Type} [Fintype ι] (b : Basis ι ℚ (B × B × B))

omit [Module.Finite ℚ B] in
/-- Uniform containment of the integral span of a triple basis in a product box. -/
theorem exists_box_of_integral_coordinates (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] :
    ∃ N : Submodule ℤ B, Submodule.IsLattice ℚ N ∧ ∀ x : Xf,
      (∀ i, (extendedFrameBasis b Af).equivFun x i ∈ Zf) → x ∈ frameBox N := by
  let S := range (fun i => (b i).1) ∪ range (fun i => (b i).2.1) ∪ range (fun i => (b i).2.2)
  have hs : S.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  let N := L ⊔ Submodule.span ℤ S
  have hN : Submodule.IsLattice ℚ N := Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ
    (show L ≤ N from le_sup_left) ((Submodule.IsLattice.fg (A := ℚ) (M := L)).sup
      (Submodule.fg_span hs))
  have hm : S ⊆ N := fun _ h => (show Submodule.span ℤ S ≤ N from le_sup_right)
    (Submodule.subset_span h)
  refine ⟨N, hN, fun x hx => ?_⟩
  let U := completedIntegralLattice N
  change x ∈ U.prod (U.prod U)
  rw [← (extendedFrameBasis b Af).sum_repr x]
  apply AddSubgroup.sum_mem
  intro i _
  rw [extendedFrameBasis_apply]
  exact ⟨integral_smul_mem N _ (hm (.inl (.inl ⟨i, rfl⟩))) _ (hx i),
    integral_smul_mem N _ (hm (.inl (.inr ⟨i, rfl⟩))) _ (hx i),
    integral_smul_mem N _ (hm (.inr ⟨i, rfl⟩)) _ (hx i)⟩

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ) [IsSimpleRing B]
    (ha : IsUnit (a : B)) [DecidableEq ι]

/-- After any scalar extension, evaluation on the original basis reads off a
coordinate with respect to the polar dual basis. -/
theorem frameTracePolar_dual_basis (R : Type) [CommRing R] [Algebra ℚ R]
    (x : (R ⊗[ℚ] B) × (R ⊗[ℚ] B) × (R ⊗[ℚ] B)) (i : ι) :
    frameTracePolar (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) x (frameExtension R (b i)) =
      (extendedFrameBasis (Basis.ofEquivFun (frameDualCoordinates b σ a ha)) R).equivFun x i := by
  let e := frameDualCoordinates b σ a ha
  let c := Basis.ofEquivFun e
  have he (j : ι) : frameTracePolar σ (a : B) (b i) (c j) = if j = i then 1 else 0 := by
    rw [frameTracePolar_swap, ← frameDualCoordinates_apply b σ a ha]
    change e (c j) i = _
    simp [c, Pi.single_apply, eq_comm]
  rw [frameTracePolar_coordinates c σ a R]
  simp [he]
  rfl

omit [Module.Finite ℚ B] [IsSimpleRing B] in
private theorem exists_box_basis (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] :
    ∃ (ι : Type) (_ : Fintype ι) (c : Basis ι ℚ V), ∀ i, frameExtension Af (c i) ∈ frameBox L := by
  let e := (finBasis ℤ L).extendOfIsLattice ℚ
  have he (i) : (1 : Af) ⊗ₜ[ℚ] e i ∈ completedIntegralLattice L := by
    have h : e i ∈ L := by
      rw [show e i = ((finBasis ℤ L i : L) : B) from (finBasis ℤ L).extendOfIsLattice_apply ℚ i]
      exact (finBasis ℤ L i).property
    exact subset_closure ⟨_, h, rfl⟩
  refine ⟨_, inferInstance, e.prod (e.prod e), ?_⟩
  rintro (i | i | i) <;> simp [frameExtension, frameBox, he]

/-- The finite frequencies whose polar character is trivial on a given box. -/
def finiteFrameAnnihilator (L : Submodule ℤ B) : Set Xf :=
  {x | ∀ y ∈ frameBox L, splitCharacter 0
    (frameTracePolar (σ.baseChange Af) (finiteLevel σ a) y x) = 1}

include ha in
/-- The annihilator of a full lattice box is contained in another full lattice box. -/
theorem exists_frameBox_annihilator_bound (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] :
    ∃ N : Submodule ℤ B, Submodule.IsLattice ℚ N ∧ finiteFrameAnnihilator σ a L ⊆ frameBox N := by
  obtain ⟨ι, _, c, hc⟩ := exists_box_basis L
  obtain ⟨N, hN, h⟩ := exists_box_of_integral_coordinates
    (Basis.ofEquivFun (frameDualCoordinates c σ a ha)) L
  refine ⟨N, hN, fun x hx => h x fun i => ?_⟩
  rw [← frameTracePolar_dual_basis, frameTracePolar_swap, ← splitCharacter_finite_eq_one]
  exact hx _ (hc i)

end Langlands.Global.WeilSiegel

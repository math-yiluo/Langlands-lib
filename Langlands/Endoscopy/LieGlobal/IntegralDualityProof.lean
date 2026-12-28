import Langlands.Endoscopy.LieGlobal.IntegralDuality

/-! # Integral duality by localization of the left dual basis -/

noncomputable section
open scoped TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open Global Global.CompletionPadic Global.RankinSelbergGlobal
open Global.RankinSelbergGlobal.SchwartzBruhatProof

universe u w t s

namespace IntegralDuality

variable {k : Type u} [Field k] [NumberField k]
  {ι : Type s} [Fintype ι] {E : Type t} [AddCommGroup E]

private theorem outside (f : ι → ι → k) :
    ∀ᶠ v : FinitePlace k in Filter.cofinite,
      ∀ i j, algebraMap k (FiniteCompletion k v) (f i j) ∈ v.adicCompletionIntegers k := by
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  exact (algebraMap k (FiniteAdeles k) (f i j)).2

private theorem scalar (ψ : AddChar (Adeles k) ℂ) (hψ : IsStandardAdditiveCharacter k ψ)
    (v : FinitePlace k) (hv : v ∉ (conductorDivisor ψ hψ).support) (y : FiniteCompletion k v) :
    (∀ r ∈ v.adicCompletionIntegers k, (localComponent ψ hψ v).complex (r * y) = 1) ↔
      y ∈ v.adicCompletionIntegers k := by
  have h := (topologicalData v).forall_mul_eq_one_iff_mem_additiveLattice
    (localComponent ψ hψ v) 0 y
  rw [← conductorDivisor_apply ψ hψ, Finsupp.notMem_support_iff.mp hv, sub_zero,
    Hecke.mem_additiveLattice_zero_iff] at h
  refine Iff.trans (forall_congr' fun r => ?_) h
  rw [Hecke.mem_additiveLattice_zero_iff]
  exact forall_congr' fun _ => Circle.coe_eq_one

private theorem topology (v : FinitePlace k) [Module (FiniteCompletion k v) E]
    [TopologicalSpace E] [IsModuleTopology (FiniteCompletion k v) E]
    (a : Module.Basis ι (FiniteCompletion k v) E) :
    let L := {x : E | ∀ i, a.repr x i ∈ v.adicCompletionIntegers k}
    IsCompact L ∧ IsOpen L := by
  let _ := IsModuleTopology.isTopologicalAddGroup (FiniteCompletion k v) E
  let O : Set (FiniteCompletion k v) := v.adicCompletionIntegers k
  let P := (Set.univ : Set ι).pi (fun _ => O)
  have hP : IsCompact P := isCompact_univ_pi fun _ => isCompact_adicCompletionIntegers k v
  have ho : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ => Valued.isOpen_valuationSubring _
  have he : {x : E | ∀ i, a.repr x i ∈ v.adicCompletionIntegers k} = a.equivFun ⁻¹' P := by
    ext x
    simp [P, O, Module.Basis.equivFun_apply]
  dsimp only
  rw [he]
  refine ⟨?_, ho.preimage (IsModuleTopology.continuous_of_linearMap a.equivFun.toLinearMap)⟩
  rw [← LinearEquiv.image_symm_eq_preimage]
  exact hP.image (IsModuleTopology.continuous_of_linearMap a.equivFun.symm.toLinearMap)

private theorem integral {F : Type*} [Field F] [Module F E] (O : ValuationSubring F)
    (a : Module.Basis ι F E) (C : LinearMap.BilinForm F E)
    (hC : ∀ i j, C (a i) (a j) ∈ O) {x y : E}
    (hx : ∀ i, a.repr x i ∈ O) (hy : ∀ i, a.repr y i ∈ O) : C x y ∈ O := by
  rw [← a.sum_repr x, map_sum, LinearMap.sum_apply, ← a.sum_repr y]
  refine sum_mem fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
  refine mul_mem (hx i) (sum_mem fun j _ => ?_)
  rw [map_smul, smul_eq_mul]
  exact mul_mem (hy j) (hC i j)

end IntegralDuality

open IntegralDuality

/-- Away from the conductor and the denominators of the pairing and dual
basis, testing the annihilator on integral multiples of dual vectors
recovers integrality of every coordinate. -/
theorem integralDuality : IntegralDualityStatement.{u,w,t,s} := by
  classical
  intro k _ _ ψ hψ V _ _ ι _ b B hB
  let d := B.dualBasis hB b
  filter_upwards [(conductorDivisor ψ hψ).support.eventually_cofinite_notMem,
    outside (fun i j => B (b i) (b j)), outside (fun i j => b.repr (d i) j)] with v hv hG hD
  intro E _ _ _ _ e C hC
  let a := (b.baseChange (FiniteCompletion k v)).map e
  let z := fun i => e (1 ⊗ₜ[k] d i)
  have ha : ∀ i, a i = e (1 ⊗ₜ[k] b i) := by
    simp only [a, Module.Basis.map_apply, Module.Basis.baseChange_apply, implies_true]
  have hgram : ∀ i j, C (a i) (a j) ∈ v.adicCompletionIntegers k := by
    intro i j
    rw [ha, ha, hC]
    exact hG i j
  have hz : ∀ i j, a.repr (z i) j ∈ v.adicCompletionIntegers k := by
    intro i j
    simp only [a, z, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact hD i j
  have hd : ∀ i, C (z i) = a.coord i := by
    intro i
    apply a.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ha]
    simp [z, d, hC, LinearMap.BilinForm.apply_dualBasis_left]
  obtain ⟨hc, ho⟩ := topology v a
  refine ⟨hc, ho, fun y => ⟨fun h i => ?_, fun hy x hx => ?_⟩⟩
  · apply (scalar ψ hψ v hv _).mp
    intro r hr
    have hmem : ∀ j, a.repr (r • z i) j ∈ v.adicCompletionIntegers k := by
      intro j
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem hr (hz i j)
    have hh := h _ hmem
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, hd, Module.Basis.coord_apply] at hh
  · have hxy := integral _ a C hgram hx hy
    simpa only [one_mul] using (scalar ψ hψ v hv _).mpr hxy 1 (one_mem _)

end Langlands.Endoscopy.LieGlobal

import Langlands.Algebra.HarishChandra.ReductiveCartanRoots
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.Algebra.HarishChandra

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] {H : LieSubalgebra k L}

namespace CartanWeightBasis

variable (c : CartanWeightBasis H ι) (A : L ≃ₗ⁅k⁆ L)

/-- The coordinate of the image of a Cartan or root basis vector on that vector. -/
def fixedAutomorphismEigenvalue (i : ι) : k := c.basis.repr (A (c.basis i)) i

omit [FiniteDimensional k L] in
private theorem mem_weightSpace_map_of_fixes
    (hA : ∀ h : H, A (h : L) = (h : L))
    {α : H → k} {v : L} (hv : v ∈ weightSpace L α) : A v ∈ weightSpace L α := by
  rw [mem_weightSpace] at hv ⊢
  intro h
  change ⁅(h : L), A v⁆ = α h • A v
  have hl : ⁅(h : L), v⁆ = α h • v := hv h
  rw [← hA h, ← A.map_lie, hl, map_smul]

private theorem span_basis_eq_weightSpace (hR : CartanRootDecomposition H)
    {i : ι} (hi : c.weight i ≠ 0) :
    k ∙ c.basis i = (weightSpace L (⇑(c.weight i))).toSubmodule := by
  have hi' : (c.weight i : H → k) ≠ 0 := fun h => hi (LinearMap.ext (congrFun h))
  have hn : weightSpace L (⇑(c.weight i)) ≠ ⊥ := by
    intro h
    exact c.basis.ne_zero i (by simpa only [h, LieSubmodule.mem_bot] using c.mem i)
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (c.mem i)))
  rw [finrank_span_singleton (c.basis.ne_zero i)]
  exact (hR.finrank_weight _ hi' hn).le

omit [FiniteDimensional k L] in
private theorem basis_mem_cartan_of_weight_zero (hR : CartanRootDecomposition H)
    {i : ι} (hi : c.weight i = 0) : c.basis i ∈ H := by
  have hb := c.mem i
  rw [hi] at hb
  change c.basis i ∈ (weightSpace L (0 : H → k)).toSubmodule at hb
  rw [hR.zero_weight] at hb
  exact hb

/-- An automorphism fixing the Cartan pointwise acts by a scalar on
    each of its root lines and by the identity on the zero weight space. -/
theorem apply_basis_of_fixes (hR : CartanRootDecomposition H)
    (hA : ∀ h : H, A (h : L) = (h : L)) (i : ι) :
    A (c.basis i) = c.fixedAutomorphismEigenvalue A i • c.basis i := by
  classical
  by_cases hi : c.weight i = 0
  · have hfix : A (c.basis i) = c.basis i := hA ⟨c.basis i, c.basis_mem_cartan_of_weight_zero hR hi⟩
    simp [fixedAutomorphismEigenvalue, hfix]
  · have hmem := mem_weightSpace_map_of_fixes A hA (c.mem i)
    change A (c.basis i) ∈ (weightSpace L (⇑(c.weight i))).toSubmodule at hmem
    rw [← c.span_basis_eq_weightSpace hR hi] at hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    rw [fixedAutomorphismEigenvalue, ← ha]
    simp

omit [FiniteDimensional k L] in
theorem fixedAutomorphismEigenvalue_eq_one_of_weight_zero
    (hR : CartanRootDecomposition H) (hA : ∀ h : H, A (h : L) = (h : L))
    {i : ι} (hi : c.weight i = 0) : c.fixedAutomorphismEigenvalue A i = 1 := by
  classical
  have hfix : A (c.basis i) = c.basis i := hA ⟨c.basis i, c.basis_mem_cartan_of_weight_zero hR hi⟩
  simp [fixedAutomorphismEigenvalue, hfix]

theorem fixedAutomorphismEigenvalue_ne_zero (hR : CartanRootDecomposition H)
    (hA : ∀ h : H, A (h : L) = (h : L)) (i : ι) : c.fixedAutomorphismEigenvalue A i ≠ 0 := by
  intro h
  have hz := c.apply_basis_of_fixes A hR hA i
  rw [h, zero_smul, ← A.map_zero] at hz
  exact c.basis.ne_zero i (A.injective hz)

theorem apply_weightSpace_of_fixes (hR : CartanRootDecomposition H)
    (hA : ∀ h : H, A (h : L) = (h : L)) {i : ι} (hi : c.weight i ≠ 0)
    {v : L} (hv : v ∈ weightSpace L (⇑(c.weight i))) :
    A v = c.fixedAutomorphismEigenvalue A i • v := by
  change v ∈ (weightSpace L (⇑(c.weight i))).toSubmodule at hv
  rw [← c.span_basis_eq_weightSpace hR hi] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, c.apply_basis_of_fixes A hR hA i, smul_comm]

/-- The eigenvalues on opposite root lines multiply to one. -/
theorem fixedAutomorphismEigenvalue_mul_of_opposite [CharZero k] (hR : CartanRootDecomposition H)
    (hA : ∀ h : H, A (h : L) = (h : L))
    {i j : ι} (hi : c.weight i ≠ 0) (hij : c.weight j = -c.weight i) :
    c.fixedAutomorphismEigenvalue A i * c.fixedAutomorphismEigenvalue A j = 1 := by
  have hi' : (c.weight i : H → k) ≠ 0 := fun h => hi (LinearMap.ext (congrFun h))
  have hn : weightSpace L (⇑(c.weight i)) ≠ ⊥ := by
    intro h
    exact c.basis.ne_zero i (by simpa only [h, LieSubmodule.mem_bot] using c.mem i)
  have hj : c.weight j ≠ 0 := hij ▸ neg_ne_zero.mpr hi
  obtain ⟨v, hv, w, hw, h, hbr, hh⟩ := hR.exists_opposite _ hi' hn
  have hw' : w ∈ weightSpace L (⇑(c.weight j)) := by
    rw [hij]
    exact hw
  have hb := congrArg (fun z : L => A z) hbr
  rw [A.map_lie, hA h, c.apply_weightSpace_of_fixes A hR hA hi hv,
    c.apply_weightSpace_of_fixes A hR hA hj hw', smul_lie, lie_smul, smul_smul, hbr] at hb
  have hne : (h : L) ≠ 0 := by
    intro hz
    have hz' : h = 0 := Subtype.ext hz
    rw [hz', map_zero] at hh
    exact (two_ne_zero : (2 : k) ≠ 0) hh.symm
  exact (smul_left_injective k hne) (hb.trans (one_smul k (h : L)).symm)

/-- In the Cartan weight basis the matrix of a pointwise Cartan-fixing
    automorphism is diagonal. -/
theorem toMatrix_of_fixes [Fintype ι] [DecidableEq ι] (hR : CartanRootDecomposition H)
    (hA : ∀ h : H, A (h : L) = (h : L)) :
    LinearMap.toMatrix c.basis c.basis A.toLinearMap =
      Matrix.diagonal (c.fixedAutomorphismEigenvalue A) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change c.basis.repr (A (c.basis j)) i = _
  rw [c.apply_basis_of_fixes A hR hA j]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

end CartanWeightBasis

end Langlands.Algebra.HarishChandra

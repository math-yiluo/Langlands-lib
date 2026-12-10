import Langlands.Algebra.HarishChandra.ReductiveCartanRoots
import Langlands.Algebra.HarishChandra.RankOneRootCoordinates
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Root charts of a reductive Cartan -/

set_option autoImplicit false

noncomputable section

open LieAlgebra LieModule
open scoped Matrix

namespace Langlands.Algebra.HarishChandra.LieRootChart

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- A Cartan weight basis and the projection along the nonzero weights. -/
structure CartanCoordinates (H : LieSubalgebra k L) (ι : Type*) where
  weights : CartanWeightBasis H ι
  decomposition : CartanRootDecomposition H
  projection : L →ₗ[k] H
  projection_eq : ∀ h : H, projection (h : L) = h
  projection_root : ∀ α : H →ₗ[k] k, α ≠ 0 →
    ∀ x ∈ weightSpace L (⇑α), projection x = 0

namespace CartanCoordinates

variable {H : LieSubalgebra k L} (A : CartanCoordinates H ι) [Fintype ι]

abbrev basis := A.weights.basis

local notation "α" => A.weights.weight

def roots : List ι := by
  classical
  exact (Finset.univ.filter fun i => α i ≠ 0).toList

@[simp] theorem mem_roots {i : ι} : i ∈ A.roots ↔ α i ≠ 0 := by
  classical
  simp [roots]

theorem projection_basis_root {i : ι} (hi : i ∈ A.roots) :
    A.projection (A.basis i) = 0 :=
  A.projection_root (α i) (A.mem_roots.mp hi) (A.basis i) (A.weights.mem i)

theorem basis_mem_cartan {i : ι} (hi : i ∉ A.roots) : A.basis i ∈ H := by
  have ha : α i = 0 := not_ne_iff.mp (fun h => hi (A.mem_roots.mpr h))
  have hm := A.weights.mem i
  change A.basis i ∈ (weightSpace L (⇑(α i)) : Submodule k L) at hm
  rw [ha] at hm
  change A.basis i ∈ (weightSpace L (0 : H → k) : Submodule k L) at hm
  rw [A.decomposition.zero_weight] at hm
  exact hm

theorem projection_basis_cartan {i : ι} (hi : i ∉ A.roots) :
    (A.projection (A.basis i) : L) = A.basis i :=
  congrArg Subtype.val (A.projection_eq ⟨A.basis i, A.basis_mem_cartan hi⟩)

theorem repr_cartan {i : ι} (hi : i ∈ A.roots) (h : H) :
    A.basis.repr (h : L) i = 0 := by
  have he : (A.basis.coord i).comp (H.incl.toLinearMap.comp A.projection) = 0 := by
    apply A.basis.ext
    intro j
    change A.basis.coord i (A.projection (A.basis j) : L) = 0
    by_cases hj : j ∈ A.roots
    · simp [A.projection_basis_root hj]
    · rw [A.projection_basis_cartan hj]
      have hji : j ≠ i := fun e => hj (e ▸ hi)
      simp [Module.Basis.coord_apply, hji]
  have hh := DFunLike.congr_fun he (h : L)
  simpa [A.projection_eq, Module.Basis.coord_apply] using hh

def weightCoords (i j : ι) : k := α i (A.projection (A.basis j))

theorem linearForm_weightCoords (i : ι) (v : ι → k) :
    RankOneSlice.linearForm (RingHom.id k) (A.weightCoords i) v =
      α i (A.projection (A.basis.equivFun.symm v)) := by
  simp only [RankOneSlice.linearForm_apply, RingHom.id_apply, Module.Basis.equivFun_symm_apply,
    map_sum, map_smul, smul_eq_mul, weightCoords, mul_comm]

section

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [DecidableEq ι]

/-- The chart's adjoint matrix is diagonal for the Cartan columns, and the
root columns have nilpotent adjoints. -/
def toData [H.IsCartanSubalgebra] : Data k L ι where
  basis := A.basis
  roots := A.roots
  nodup := by classical exact Finset.nodup_toList _
  weight := A.weightCoords
  weight_zero i j hj := by simp [weightCoords, A.projection_basis_root hj]
  diagonal j hj := by
    ext l i
    have he : ⁅A.basis j, A.basis i⁆ = A.weightCoords i j • A.basis i := by
      rw [← A.projection_basis_cartan hj]
      exact (mem_weightSpace _ _).mp (A.weights.mem i) (A.projection (A.basis j))
    rw [adjointMatrix, LinearMap.toMatrix_apply]
    change A.basis.repr ⁅A.basis j, A.basis i⁆ l = _
    rw [he, map_smul]
    by_cases hi : l = i
    · subst l
      simp
    · rw [Matrix.diagonal_apply_ne _ hi]
      simp [Module.Basis.repr_self, hi]
  weight_ne_zero i hi := by
    intro he
    apply A.mem_roots.mp hi
    ext h
    have hn := A.linearForm_weightCoords i (A.basis.equivFun (h : L))
    rw [he, A.basis.equivFun.symm_apply_apply, A.projection_eq] at hn
    simpa [RankOneSlice.linearForm_apply] using hn.symm
  nilpotent i hi :=
    isNilpotent_ad_of_mem_rootSpace H (χ := ⇑(α i))
      (fun h => A.mem_roots.mp hi (LinearMap.ext (congrFun h)))
      (weightSpace_le_genWeightSpace L _ (A.weights.mem i))

end

private theorem nonzero_weightSpace {ψ : H → k} {x : L}
    (hx : x ∈ weightSpace L ψ) (hx0 : x ≠ 0) : weightSpace L ψ ≠ ⊥ := by
  intro h
  exact hx0 (by simpa [h] using hx)

private theorem scalar_of_mem_weight {i : ι} (hi : i ∈ A.roots)
    {x : L} (hx : x ∈ weightSpace L (⇑(α i))) : ∃ a : k, a • A.basis i = x := by
  have hb := A.weights.mem i
  have hn := nonzero_weightSpace hb (A.basis.ne_zero i)
  have hα : (α i : H → k) ≠ 0 := fun h =>
    A.mem_roots.mp hi (LinearMap.ext (congrFun h))
  have hd := A.decomposition.finrank_weight (α i) hα hn
  have hbi : (⟨A.basis i, hb⟩ : weightSpace L (⇑(α i))) ≠ 0 := by
    intro h
    exact A.basis.ne_zero i (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hbi).mp hd ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [DecidableEq ι]

/-- The chosen basis contains the opposite of every root direction. Rescale
the opposite basis vector to give a normalized coroot bracket. -/
theorem exists_rootPair [H.IsCartanSubalgebra] {i : ι} (hi : i ∈ A.roots) :
    ∃ (j : ι) (R : RootPair A.toData i j) (h : H),
      R.coroot = (h : L) ∧ α j = -α i ∧ α i h = 2 := by
  have hα : (α i : H → k) ≠ 0 := fun h => A.mem_roots.mp hi (LinearMap.ext (congrFun h))
  obtain ⟨e, he, f, hf, h, hef, hh⟩ :=
    A.decomposition.exists_opposite (α i) hα
      (nonzero_weightSpace (A.weights.mem i) (A.basis.ne_zero i))
  have hh0 : (h : L) ≠ 0 := by
    intro hz
    have : h = 0 := Subtype.ext hz
    rw [this, map_zero] at hh
    norm_num at hh
  have hf0 : f ≠ 0 := fun heq => hh0 (by rw [← hef, heq, lie_zero])
  have hneg : (-α i) ≠ 0 := neg_ne_zero.mpr (A.mem_roots.mp hi)
  obtain ⟨j, hj⟩ := A.weights.exists_index (-α i) hneg (nonzero_weightSpace hf hf0)
  have hjr : j ∈ A.roots := A.mem_roots.mpr (hj.symm ▸ hneg)
  have hij : i ≠ j := by
    intro heq
    have hs : α i = -α i := heq ▸ hj
    have hs' := DFunLike.congr_fun hs h
    change α i h = -(α i h) at hs'
    rw [hh] at hs'
    norm_num at hs'
  obtain ⟨a, ha⟩ := A.scalar_of_mem_weight hi he
  have hf' : f ∈ weightSpace L (⇑(α j)) := by rw [hj]; exact hf
  obtain ⟨c, hc⟩ := A.scalar_of_mem_weight hjr hf'
  have hw : ⁅A.basis i, (a * c) • A.basis j⁆ = (h : L) := by
    rw [← hef, ← ha, ← hc, smul_lie, lie_smul, mul_smul, lie_smul]
  have hac : a * c ≠ 0 := fun hz => hh0 (by rw [← hw, hz, zero_smul, lie_zero])
  let R : RootPair A.toData i j :=
    { left_mem := hi
      right_mem := hjr
      ne := hij
      weight_neg := by funext l; change α j _ = -α i _; rw [hj]; rfl
      coroot := h
      coroot_cartan := fun _ hl => A.repr_cartan hl h
      scale := Units.mk0 _ hac
      bracket := hw
      weight_coroot := by
        change RankOneSlice.linearForm (RingHom.id k) (A.weightCoords i) (A.basis.equivFun h) = 2
        rw [A.linearForm_weightCoords, A.basis.equivFun.symm_apply_apply, A.projection_eq]
        exact hh }
  exact ⟨j, R, h, rfl, hj, hh⟩

open GenericRootArc RootArcLocalization in
theorem eval_rootFactor [H.IsCartanSubalgebra] {i : ι} (hi : i ∈ A.roots) (h : H) :
    (rootFactor A.toData.matrix A.roots i).eval (A.basis.equivFun h) = -α i h := by
  let f := MvPolynomial.eval₂Hom (RingHom.id k) (A.basis.equivFun h)
  have hf : f.comp MvPolynomial.C = algebraMap k k := by ext x; simp [f]
  have hb : base A.roots f = A.basis.equivFun h := by
    funext l
    by_cases hl : l ∈ A.roots
    · simp [base, hl, show A.basis.equivFun (h : L) l = 0 from A.repr_cartan hl h]
    · simp [base, hl, f]
  have he := A.toData.map_rootFactor f hf hi
  change f _ = -RankOneSlice.linearForm (RingHom.id k) (A.weightCoords i) (base A.roots f) at he
  rw [hb, A.linearForm_weightCoords, A.basis.equivFun.symm_apply_apply, A.projection_eq] at he
  exact he

open RootArcLocalization in
theorem not_associated_rootFactor [H.IsCartanSubalgebra] {i j l : ι}
    (R : RootPair A.toData i j) (hop : α j = -α i) (hl : l ∈ R.active) :
    ¬ Associated (rootFactor A.toData.matrix A.roots i) (rootFactor A.toData.matrix A.roots l) := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hli := (R.mem_active l).mp hl
  have he : α l = c • α i := by
    ext h
    have hh := congrArg (MvPolynomial.eval (A.basis.equivFun (h : L))) hu
    simp only [hcu, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      A.eval_rootFactor R.left_mem, A.eval_rootFactor hli.1] at hh
    change α l h = c * α i h
    linear_combination hh
  have hn := A.mem_roots.mp R.left_mem
  have hα : (α i : H → k) ≠ 0 := fun h => hn (LinearMap.ext (congrFun h))
  have hco : (⇑(α l) : H → k) = c • (⇑(α i) : H → k) :=
    congrArg (fun w : H →ₗ[k] k => (w : H → k)) he
  have hl' : weightSpace L (c • (α i : H → k)) ≠ ⊥ :=
    hco ▸ nonzero_weightSpace (A.weights.mem l) (A.basis.ne_zero l)
  rcases A.decomposition.reduced (α i) hα
    (nonzero_weightSpace (A.weights.mem i) (A.basis.ne_zero i)) c hc.ne_zero hl' with hc' | hc'
  · exact hli.2.1 (A.weights.unique_index l i (A.mem_roots.mp hli.1) (by simpa [hc'] using he))
  · apply hli.2.2 (A.weights.unique_index l j (A.mem_roots.mp hli.1) _)
    rw [hop]
    ext h
    have h' := DFunLike.congr_fun he h
    change α l h = c * α i h at h'
    rwa [hc', neg_one_mul] at h'

end CartanCoordinates

end Langlands.Algebra.HarishChandra.LieRootChart

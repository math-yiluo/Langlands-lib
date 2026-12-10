import Langlands.Algebra.AdjointCentralizerTransverseAction
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.Determinant

/-! # The transverse adjoint determinant on a splitting Cartan -/

open Function LieAlgebra LieModule Module Set Submodule

noncomputable section

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The roots nonzero on the parameter of the centralizer slice. -/
abbrev CartanTransverseRoots (s : H) := {i : H.root // i.1 s ≠ 0}

instance (s : H) : Fintype (CartanTransverseRoots s) := Fintype.ofFinite _

local notation "AdRange" s => LinearMap.range (ad K L (s : L))

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
/-- Choose a nonzero vector in a root space of a splitting Cartan. -/
def cartanRootVector (i : H.root) : L := i.1.exists_ne_zero.choose

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private theorem cartanRootVector_mem (i : H.root) :
    cartanRootVector i ∈ rootSpace H i.1 := i.1.exists_ne_zero.choose_spec.1

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private theorem cartanRootVector_ne_zero (i : H.root) : cartanRootVector i ≠ 0 :=
  i.1.exists_ne_zero.choose_spec.2

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
private theorem cartanTransverseRootVectors_independent (s : H) :
    LinearIndependent K (fun i : CartanTransverseRoots s ↦ cartanRootVector i.1) := by
  have h := LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H L)
  let w : CartanTransverseRoots s → Weight K H L := fun i ↦ i.1.1
  have hw : Injective w := Subtype.val_injective.comp Subtype.val_injective
  exact (h.comp hw).linearIndependent _ (fun i ↦ cartanRootVector_mem i.1)
    (fun i ↦ cartanRootVector_ne_zero i.1)

private theorem span_cartanTransverseRootVectors (s : H) :
    span K (Set.range (fun i : CartanTransverseRoots s ↦ cartanRootVector i.1)) = AdRange s := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    let e := cartanRootVector i.1
    refine ⟨(i.1.1 s)⁻¹ • e, ?_⟩
    rw [map_smul]
    change (i.1.1 s)⁻¹ • ⁅(s : L), e⁆ = e
    have he : ⁅(s : L), e⁆ = i.1.1 s • e :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (cartanRootVector_mem i.1) s
    rw [he, smul_smul, inv_mul_cancel₀ i.2, one_smul]
  · rintro _ ⟨v, rfl⟩
    have hv : v ∈ ⨆ α : Weight K H L, rootSpace H α := by
      rw [iSup_genWeightSpace_eq_top']
      exact LieSubmodule.mem_top v
    refine LieSubmodule.iSup_induction _
      (motive := fun v ↦ ad K L (s : L) v ∈
        span K (Set.range (fun i : CartanTransverseRoots s ↦ cartanRootVector i.1))) hv ?_ ?_ ?_
    · intro α y hy
      change ⁅s, y⁆ ∈ _
      rw [IsKilling.lie_eq_smul_of_mem_rootSpace hy s]
      by_cases hα : α s = 0
      · simp [hα]
      · have ha : α.IsNonZero := fun h ↦ hα (congrFun h s)
        let i : CartanTransverseRoots s := ⟨⟨α, by simpa [LieSubalgebra.root] using ha⟩, hα⟩
        have hr : (rootSpace H α).toSubmodule = K ∙ cartanRootVector i.1 :=
          IsKilling.toSubmodule_rootSpace_eq_span α ha _ (cartanRootVector_ne_zero i.1)
            (cartanRootVector_mem i.1)
        apply Submodule.smul_mem
        exact (Submodule.span_mono
          (singleton_subset_iff.mpr (mem_range_self i))) (hr ▸ hy)
    · rw [map_zero]
      exact zero_mem _
    · intro y z hy hz
      rw [map_add]
      exact add_mem hy hz

/-- The root vectors for the roots nonzero on `s` give a basis of the range of
the adjoint action of `s`. -/
def cartanTransverseRootBasis (s : H) : Basis (CartanTransverseRoots s) K (AdRange s) :=
  (Basis.span (cartanTransverseRootVectors_independent s)).map
    (LinearEquiv.ofEq _ _ (span_cartanTransverseRootVectors s))

theorem coe_cartanTransverseRootBasis_apply (s : H) (i : CartanTransverseRoots s) :
    (cartanTransverseRootBasis s i : L) = cartanRootVector i.1 := by
  simp [cartanTransverseRootBasis]

omit [CharZero K] [IsTriangularizable K H L] in
theorem cartan_mem_adjointCentralizer (s x : H) :
    (x : L) ∈ adjointCentralizer (K := K) (s : L) :=
  congrArg ((↑) : H → L) (trivial_lie_zero H H s x)

/-- On a splitting Cartan, the transverse determinant is the product of those
root values whose roots do not vanish on the centralizer parameter. -/
theorem det_adjointCentralizerTransverseAction_cartan (s x : H) :
    LinearMap.det (adjointCentralizerTransverseAction (s : L)
      ⟨x, cartan_mem_adjointCentralizer s x⟩) = ∏ i : CartanTransverseRoots s, i.1.1 x := by
  classical
  let b := cartanTransverseRootBasis s
  let A := adjointCentralizerTransverseAction (s : L) ⟨x, cartan_mem_adjointCentralizer s x⟩
  have hA (i : CartanTransverseRoots s) : A (b i) = i.1.1 x • b i := by
    apply Subtype.ext
    change ⁅(x : L), (b i : L)⁆ = i.1.1 x • (b i : L)
    rw [coe_cartanTransverseRootBasis_apply]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (cartanRootVector_mem i.1) x
  have hM : LinearMap.toMatrix b b A =
      Matrix.diagonal (fun i : CartanTransverseRoots s ↦ i.1.1 x) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hA j, map_smul, Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  change LinearMap.det A = _
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal]

end Langlands.Algebra

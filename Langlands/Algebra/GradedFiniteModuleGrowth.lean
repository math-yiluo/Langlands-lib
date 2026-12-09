import Langlands.Algebra.GradedModulePolynomialGrowth
import Mathlib.RingTheory.FiniteType

/-! # Graded growth of finite modules -/

open Function Set

set_option autoImplicit false

namespace Langlands.Algebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

section Decomposition

variable (M : ℕ → Submodule k V) [DirectSum.Decomposition M]

/-- Projection onto a homogeneous piece, viewed as an endomorphism. -/
def gradeProjection (n : ℕ) : V →ₗ[k] V :=
  (M n).subtype.comp ((DirectSum.component k ℕ (fun i ↦ M i) n).comp
    (DirectSum.decomposeLinearEquiv M).toLinearMap)

theorem gradeProjection_apply (n : ℕ) (v : V) :
    gradeProjection M n v = (DirectSum.decompose M v n : V) := rfl

theorem gradeProjection_of_mem {m : ℕ} (n : ℕ) {v : V} (hv : v ∈ M m) :
    gradeProjection M n v = if m = n then v else 0 := by
  by_cases h : m = n
  · subst n
    simp [gradeProjection_apply, DirectSum.decompose_of_mem_same M hv]
  · simp [gradeProjection_apply, h, DirectSum.decompose_of_mem_ne M hv h]

theorem gradeProjection_commutes (f : Module.End k V)
    (hf : ∀ n v, v ∈ M n → f v ∈ M n) (n : ℕ) (v : V) :
    gradeProjection M n (f v) = f (gradeProjection M n v) := by
  induction v using DirectSum.Decomposition.inductionOn M with
  | zero => simp
  | @homogeneous i v =>
    rw [gradeProjection_of_mem M n (hf i v v.property), gradeProjection_of_mem M n v.property]
    split_ifs <;> simp
  | add v w hv hw => simp only [map_add, hv, hw]

/-- A submodule preserved by the homogeneous projections inherits the decomposition. -/
@[instance_reducible]
noncomputable def decomposition_comap (U : Submodule k V)
    (hU : ∀ n v, v ∈ U → gradeProjection M n v ∈ U) :
    DirectSum.Decomposition (fun n ↦ (M n).comap U.subtype) := by
  classical
  let D (n : ℕ) := (M n).comap U.subtype
  have hI : iSupIndep D := by
    have hM := (DirectSum.Decomposition.isInternal M).submodule_iSupIndep
    rw [iSupIndep_def] at hM ⊢
    intro n
    have hle : (⨆ i, ⨆ _ : i ≠ n, D i) ≤ (⨆ i, ⨆ _ : i ≠ n, M i).comap U.subtype := by
      refine iSup_le fun i ↦ iSup_le fun hi ↦ Submodule.comap_mono ?_
      exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    refine Disjoint.mono_right hle ?_
    change Disjoint ((M n).comap U.subtype) ((⨆ i, ⨆ _ : i ≠ n, M i).comap U.subtype)
    rw [disjoint_iff, ← Submodule.comap_inf, (hM n).eq_bot, Submodule.comap_bot,
      Submodule.ker_subtype]
  have htop : iSup D = ⊤ := by
    refine top_unique fun v _ ↦ ?_
    let s := (DirectSum.decompose M v.val).support
    let p (n : ℕ) : U :=
      ⟨gradeProjection M n v.val, hU n v.val v.property⟩
    have hs : ∑ n ∈ s, p n = v := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, p, gradeProjection_apply] using
        DirectSum.sum_support_decompose M v.val
    rw [← hs]
    exact (iSup D).sum_mem fun i _ ↦ (le_iSup D i) ((DirectSum.decompose M v.val i).property)
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hI htop).chooseDecomposition

end Decomposition

section Growth

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Degree zero in a multiplicative grading is a subalgebra. -/
def degreeZeroSubalgebra (F : ℕ → Submodule k A) (h1 : 1 ∈ F 0)
    (hmul : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) : Subalgebra k A where
  carrier := F 0
  add_mem' := (F 0).add_mem
  mul_mem' ha hb := hmul ha hb
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (F 0).smul_mem c h1

variable [Module A V] [IsScalarTower k A V]

/-- A finite module over a finite-type algebra has polynomial growth in a
multiplicative grading with finite-dimensional module pieces. -/
theorem exists_polynomialGradedGrowth_of_finite
    (F : ℕ → Submodule k A) [DirectSum.Decomposition F] [Algebra.FiniteType k A]
    (M : ℕ → Submodule k V) [DirectSum.Decomposition M] [Module.Finite A V]
    [∀ n, FiniteDimensional k (M n)]
    (h1 : 1 ∈ F 0) (hmul : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (hsmul : ∀ {i j a v}, a ∈ F i → v ∈ M j → a • v ∈ M (i + j)) :
    ∃ d : ℕ, HasPolynomialGradedGrowth M d := by
  classical
  let A₀ := degreeZeroSubalgebra F h1 hmul
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let I := Σ x : s, ↥((DirectSum.decompose F x.val).support.erase 0)
  let a (i : I) := (DirectSum.decompose F i.1.val i.2.val : A)
  let d (i : I) := i.2.val
  have hd (i : I) : 0 < d i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase i.2.property)
  have hA : Algebra.adjoin k (range a ∪ (A₀ : Set A)) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    rw [← DirectSum.sum_support_decompose F x]
    refine Subalgebra.sum_mem _ fun n hn ↦ ?_
    by_cases hz : n = 0
    · subst n
      exact Algebra.subset_adjoin (Or.inr (DirectSum.decompose F x 0).property)
    · exact Algebra.subset_adjoin (Or.inl ⟨⟨⟨x, hx⟩, ⟨n, Finset.mem_erase.mpr ⟨hz, hn⟩⟩⟩, rfl⟩)
  obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := V)
  let J := Σ x : Fin m, ↥(DirectSum.decompose M (u x)).support
  let v (i : J) := (DirectSum.decompose M (u i.1) i.2.val : V)
  let e (i : J) := i.2.val
  have hv (i : J) : v i ∈ M (e i) := (DirectSum.decompose M (u i.1) i.2.val).property
  have hgen : Submodule.span A (range v) = ⊤ := by
    apply top_unique
    rw [← hu]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← DirectSum.sum_support_decompose M (u i)]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.subset_span ⟨⟨i, ⟨n, hn⟩⟩, rfl⟩
  have ha (i : I) (n : ℕ) (v : V) (hv : v ∈ M n) : a i • v ∈ M (d i + n) :=
    hsmul (DirectSum.decompose F i.1.val i.2.val).property hv
  have hzero (a : A) (ha : a ∈ A₀) (n : ℕ) (v : V) (hv : v ∈ M n) : a • v ∈ M n := by
    simpa only [zero_add] using hsmul (show a ∈ F 0 from ha) hv
  exact ⟨Fintype.card I, finrank_iSup_le_polynomial_of_graded_generators
    M A₀ a d e v hd hv hgen hzero ha hA⟩

end Growth

end Langlands.Algebra

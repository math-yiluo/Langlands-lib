import Langlands.Global.HalfSpaceLatticeBound
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Uniform lattice pairs in finite-dimensional normed spaces -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set Metric

namespace Langlands.Global.WeilSiegel

variable {ι : Type*} [Fintype ι]

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]

private theorem exists_radius (b : Basis ι ℝ V) :
    ∃ R : ℝ, 0 < R ∧ μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V < μ (ball (0 : V) R) := by
  have hm : Monotone (fun n : ℕ => ball (0 : V) (n+1 : ℝ)) :=
    fun _ _ h => ball_subset_ball (by gcongr)
  have hf : μ (ZSpan.fundamentalDomain b) < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  have h : μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V < μ (⋃ n : ℕ, ball (0 : V) (n+1 : ℝ)) := by
    rw [iUnion_ball_nat_succ,measure_univ_of_isAddLeftInvariant]
    exact ENNReal.mul_lt_top hf (by finiteness)
  rw [hm.measure_iUnion,lt_iSup_iff] at h
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by positivity,hn⟩

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common pair of reciprocal estimates for determinant-one deformations
of a lattice, with the second vector avoiding a subspace assigned to the first. -/
def HasReciprocalLatticePairs (L : Submodule ℤ E) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ g : E ≃ₗ[ℝ] E, |g.toLinearMap.det| = 1 →
    ∀ K : E → Submodule ℝ E, (∀ x ∈ L, x ≠ 0 → 2 * finrank ℝ (K x) = finrank ℝ E) →
    ∃ (s : ℝ) (x y : E), 1 ≤ s ∧ x ∈ L ∧ y ∈ L ∧ x ≠ 0 ∧ y ∉ K x ∧
      s * ‖g x‖ ≤ C ∧ ‖g y‖ ≤ s * C

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem hasReciprocalLatticePairs_span (b : Basis ι ℝ E) :
    HasReciprocalLatticePairs (Submodule.span ℤ (Set.range b)) := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let e : E ≃ₗ[ℝ] V := (toEuclidean (E := E)).toLinearEquiv
  let : Nontrivial V := e.injective.nontrivial
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let b' := b.map e
  let L := Submodule.span ℤ (Set.range b)
  let L' := (Submodule.span ℤ (Set.range b')).toAddSubgroup
  have hmem (x : L') : e.symm (x : V) ∈ L := by
    have he : (Submodule.span ℤ (Set.range b')).map (e.symm.toLinearMap.restrictScalars ℤ) = L := by
      rw [Submodule.map_span,← Set.range_comp]
      have eq : (e.symm.toLinearMap.restrictScalars ℤ) ∘ b' = b := by
        funext i
        exact e.symm_apply_apply (b i)
      rw [eq]
    rw [← he]
    exact ⟨_,x.property,rfl⟩
  let μ : Measure V := Measure.addHaar
  obtain ⟨R,hR,hvol⟩ := exists_radius μ b'
  let f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := max 1 (‖f‖ * R)
  refine ⟨C,le_max_left _ _,?_⟩
  intro g hg K hK
  let g' := e.symm.trans (g.trans e)
  have hg' : |g'.toLinearMap.det| = 1 := by
    change |(e.toLinearMap ∘ₗ g.toLinearMap ∘ₗ e.symm.toLinearMap).det| = 1
    rw [LinearMap.det_conj,hg]
  let K' : L' → Submodule ℝ V := fun x => (K (e.symm x)).map g.toLinearMap |>.map e.toLinearMap
  have hne (x : L') (hx : x ≠ 0) : e.symm (x : V) ≠ 0 :=
    e.symm.map_ne_zero_iff.mpr (fun he => hx (Subtype.ext he))
  have hd (x : L') (hx : x ≠ 0) : 2 * finrank ℝ (K' x) = finrank ℝ V := by
    unfold K'
    rw [e.finrank_map_eq,g.finrank_map_eq,hK _ (hmem x) (hne x hx)]
    exact e.finrank_eq
  let : Countable L' := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨s,x,y,hs,hx,hy,hx',hy'⟩ := exists_lattice_reciprocal_pair
    (ZSpan.isAddFundamentalDomain' b' μ) hvol g' hg' K' hd
  have hb (u : L') : ‖g (e.symm u)‖ ≤ ‖f‖ * ‖g' u‖ := by
    have hf : f (g' u) = g (e.symm u) := e.symm_apply_apply _
    exact hf ▸ f.le_opNorm (g' u)
  refine ⟨s,e.symm x,e.symm y,hs,hmem x,hmem y,hne x hx,?_,?_,?_⟩
  · intro hm
    exact hy ⟨_,⟨_,hm,rfl⟩,rfl⟩
  · refine (mul_le_mul_of_nonneg_left (hb x) (zero_le_one.trans hs)).trans ?_
    rw [mul_left_comm,hx']
    exact le_max_right _ _
  · refine (hb y).trans ((mul_le_mul_of_nonneg_left hy'.le (norm_nonneg _)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hs)

end Langlands.Global.WeilSiegel

import Langlands.Stabilization.Ordinary.Spectral.VisibleClasses
import Langlands.Stabilization.Ordinary.Spectral.SliceRegrouping

/-! Common finite support for the grouped discrete sums on a projected test. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.TraceFormula.Ordinary Langlands.Endoscopy.Global
open Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) {Λ : Type*}

/-- Ordinary labels detected by individual characters and images of the
labels detected by any one of the active proper terms before weighting. -/
def visibleLabels (i : ι) (t : ℝ) (x : (A.site i).Test) : Set (P.Ω i) :=
  (label (P.coord i) '' (Function.support fun π : (A.site i).data.Support t =>
    (A.site i).supportForm π x)) ∪
  ⋃ c ∈ A.active i x, P.push i c '' (Function.support fun ν =>
    P.residualSlice (A.next i c) id ν (t + (A.link i c).shift)
      ((A.link i c).valid.representative x))

variable {i : ι} {t : ℝ} {x : (A.site i).Test} {p : P.Ω i → Λ} {ω : Λ}

theorem traceSlice_zero (h : ω ∉ p '' P.visibleLabels i t x) :
    P.traceSlice i p ω t x = 0 := by
  change selectedValue _ t (fibre (fun j => p ∘ P.coord i j) ω) x = 0
  unfold selectedValue
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro π
  have hp : (A.site i).supportForm π.val x = 0 := by
    by_contra hn
    exact h ⟨_, Or.inl ⟨π.val, hn, rfl⟩,
      (mem_fibre (fun j => p ∘ P.coord i j) π.val ω).mp π.property⟩
  exact mul_eq_zero_of_right _ hp

theorem auxiliarySlice_zero (h : ω ∉ p '' P.visibleLabels i t x)
    (c : ProperClass (A.site i).S) (hc : c ∈ A.active i x) :
    P.auxiliarySlice i p ω t c ((A.link i c).valid.representative x) = 0 := by
  rw [← (P.auxiliarySlice_hasSum i p ω t c _).tsum_eq]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro ν
  by_contra hn
  exact h ⟨_, Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, ν.val, hn, rfl⟩), ν.property⟩

theorem properSlice_zero (h : ω ∉ p '' P.visibleLabels i t x) :
    P.properSlice i p ω t x = 0 := by
  change A.combine i (P.auxiliarySlice i p ω t) x = 0
  rw [A.combine_apply]
  exact Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ (P.auxiliarySlice_zero h c hc)

theorem residualSlice_zero (h : ω ∉ p '' P.visibleLabels i t x) :
    P.residualSlice i p ω t x = 0 := by
  rw [P.residualSlice_eq, LinearMap.sub_apply, P.traceSlice_zero h, P.properSlice_zero h, sub_zero]

theorem endoscopicSlice_zero (h : ω ∉ p '' P.visibleLabels i t x) :
    P.endoscopicSlice i p ω t x = 0 := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [P.endoscopicSlice_quasi i hq, P.traceSlice_zero h]
  · rw [endoscopicSlice, ite_eq_right hq, add_zero, P.properSlice_zero h]

theorem residualSlice_support (i : ι) (p : P.Ω i → Λ) (t : ℝ) (x : (A.site i).Test) :
    (Function.support fun ω => P.residualSlice i p ω t x) ⊆ p '' P.visibleLabels i t x :=
  fun _ hn => Classical.byContradiction fun h => hn (P.residualSlice_zero h)

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

/-- The compact profile assumption is used only on ordinary components.
Every shift in the recursion preserves the nonnegative range of radii. -/
theorem finite_visibleLabels
    (hf : ∀ i s, 0 ≤ s → ∀ j, ((A.site i).data.component j).FiniteProfiles s)
    (i : ι) (t : ℝ) (ht : 0 ≤ t) (x : (A.site i).Test) :
    (P.visibleLabels i t x).Finite := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    refine Set.Finite.union ?_ ?_
    · exact ((A.site i).locallyFinite_of_profiles (Function.Embedding.refl _)
        (hf i t ht) x).image (label (P.coord i))
    · refine (A.active i x).finite_toSet.biUnion fun c _ => ?_
      apply Set.Finite.image
      have hu := ih (A.next i c) (A.decrease i c) _
        (add_nonneg ht (A.link i c).shift.coe_nonneg) ((A.link i c).valid.representative x)
      exact (hu.image id).subset (P.residualSlice_support _ id _ _)

/-- Any finite set containing the grouped visible labels computes all
four distributions, even if labels merge under the grouping map. -/
theorem sum_slices (s : Finset Λ) (hs : p '' P.visibleLabels i t x ⊆ ↑s) :
    (∑ ω ∈ s, P.traceSlice i p ω t x) = (A.site i).ordinary t x ∧
    (∑ ω ∈ s, P.properSlice i p ω t x) = A.proper i t x ∧
    (∑ ω ∈ s, P.residualSlice i p ω t x) = A.residual i t x ∧
    (∑ ω ∈ s, P.endoscopicSlice i p ω t x) = A.endoscopic i t x := by
  have hz (ω : Λ) (hw : ω ∉ s) : ω ∉ p '' P.visibleLabels i t x := fun h => hw (hs h)
  exact ⟨(tsum_eq_sum (fun ω hw => P.traceSlice_zero (hz ω hw))).symm.trans
      (P.hasSum_traceSlice i p t x).tsum_eq,
    (tsum_eq_sum (fun ω hw => P.properSlice_zero (hz ω hw))).symm.trans
      (P.hasSum_properSlice i p t x).tsum_eq,
    (tsum_eq_sum (fun ω hw => P.residualSlice_zero (hz ω hw))).symm.trans
      (P.hasSum_residualSlice i p t x).tsum_eq,
    (tsum_eq_sum (fun ω hw => P.endoscopicSlice_zero (hz ω hw))).symm.trans
      (P.hasSum_endoscopicSlice i p t x).tsum_eq⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

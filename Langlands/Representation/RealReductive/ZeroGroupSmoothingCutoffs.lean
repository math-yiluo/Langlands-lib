import Langlands.Representation.RealReductive.InductionSmoothing
import Langlands.Representation.RealReductive.ZeroGroupLeftSmoothing
import Mathlib.Topology.UrysohnsLemma

/-! # Positive kernels and compact cutoffs on the norm-one group -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Langlands.RealReductive Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- A nonnegative ambient bump restricts to a compactly supported kernel of mass one. -/
theorem exists_normalized_zeroGroupKernel (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] :
    ∃ φ : A → ℝ, ContDiff ℝ ∞ φ ∧ (∀ a, 0 ≤ φ a) ∧
      IsCompact (R.zeroGroupToAlgebra ⁻¹' tsupport φ) ∧
      (∫ y, φ (R.zeroGroupToAlgebra y) ∂μ) = 1 := by
  let := R.t2Space
  let ι := R.zeroGroupToAlgebra
  obtain ⟨ψ, hψs, hψc, hψd, hψr, hψ1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (Metric.ball_mem_nhds (1 : A) (by norm_num : (0 : ℝ) < 1 / 2))
  have hψ0 (a : A) : 0 ≤ ψ a := (hψr ⟨a, rfl⟩).1
  have hunit : tsupport ψ ⊆ range (Units.val : Aˣ → A) := by
    intro a ha
    have hb : a ∈ Metric.ball (1 : A) 1 := Metric.ball_subset_ball (by norm_num) (hψs ha)
    have hu : IsUnit a := by
      by_contra hn
      exact nonunits.subset_compl_ball hn hb
    exact ⟨hu.unit, hu.unit_spec⟩
  have hK : IsCompact (ι ⁻¹' tsupport ψ) :=
    (R.zeroReductive hI).isCompact_preimage_coe_toUnits hψc hunit
  have hκc : HasCompactSupport (ψ ∘ ι) := by
    refine HasCompactSupport.intro hK fun y hy => ?_
    change ψ (ι y) = 0
    exact image_eq_zero_of_notMem_tsupport hy
  have hκ1 : (ψ ∘ ι) 1 ≠ 0 := by
    simp [ι, hψ1]
  let c := ∫ y, ψ (ι y) ∂μ
  have hκ : Continuous (ψ ∘ ι) := hψd.continuous.comp R.continuous_zeroGroupToAlgebra
  have hc : 0 < c := hκ.integral_pos_of_hasCompactSupport_nonneg_nonzero hκc
    (fun y => hψ0 (ι y)) hκ1
  refine ⟨fun a => c⁻¹ * ψ a, contDiff_const.mul hψd,
    fun a => mul_nonneg (inv_nonneg.mpr hc.le) (hψ0 a), ?_, ?_⟩
  · have hEq : Function.support (fun a => c⁻¹ * ψ a) = Function.support ψ := by
      ext a
      simp [hc.ne']
    simpa only [tsupport, hEq] using hK
  · rw [integral_const_mul, inv_mul_cancel₀ hc.ne']

/-- An increasing sequence of continuous compact cutoffs in `[0, 1]` that equals
one eventually on every compact set. -/
def IsMonotoneCompactCutoffSequence (c : ℕ → R.zeroGroup → ℝ) : Prop :=
  Monotone c ∧
    (∀ j, Continuous (c j) ∧ HasCompactSupport (c j)) ∧
    (∀ j g, c j g ∈ Icc (0 : ℝ) 1) ∧
    ∀ S : Set R.zeroGroup, IsCompact S → ∃ j, EqOn (c j) 1 S

/-- A compact exhaustion gives an increasing sequence of compact cutoffs. -/
theorem exists_monotone_zeroGroupCutoffs :
    ∃ c : ℕ → R.zeroGroup → ℝ, R.IsMonotoneCompactCutoffSequence c := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let K := CompactExhaustion.choice R.zeroGroup
  have h (j : ℕ) := exists_continuous_one_zero_of_isCompact (K.isCompact j)
    isOpen_interior.isClosed_compl (s := K j) (t := (interior (K (j + 1)))ᶜ)
    (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ j))
  choose c hone hzero hcompact hrange using h
  refine ⟨fun j => c j, monotone_nat_of_le_succ (fun j g => ?_),
    fun j => ⟨(c j).continuous, hcompact j⟩, hrange, ?_⟩
  · by_cases hg : g ∈ interior (K (j + 1))
    · rw [hone (j + 1) (interior_subset hg)]
      exact (hrange j g).2
    · rw [hzero j hg]
      exact (hrange (j + 1) g).1
  · intro S hS
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hS
    exact ⟨j, fun _ hg => hone j (hj hg)⟩

end Langlands.RealReductive.RealReductiveGroup

import Langlands.Analysis.FourierInductionRows
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Compact cutoffs for induction in proper coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MeasureTheory Set Topology
open scoped ContDiff Pointwise

namespace Langlands.Analysis

variable {G X Y V E : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure G} {ν : Measure X} {η : Measure Y}
  {C : CompactInductionCoordinates μ ν (η.prod (volume : Measure E))} {i : Y → V}

/-- The inducing variables enter the group by a proper map, before
right multiplication by the compact coordinate. The coordinates of the
fibre variable are themselves proper. -/
structure ProperInductionChart
    (C : CompactInductionCoordinates μ ν (η.prod (volume : Measure E))) (i : Y → V) where
  p : Y × E → G
  proper : IsProperMap p
  factor : ∀ y q, C.j (y,q) = p q * C.k y
  continuous : Continuous C.k
  fibre : IsProperMap i

namespace ProperInductionChart

/-- Cut off a locally smooth expression around a compact set, keeping
all its zeros, including those outside the region of smoothness. -/
theorem exists_cutoff {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {S O : Set D} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    {h : D → ℂ} (hh : ContDiffOn ℝ ∞ h O) :
    ∃ g : D → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ EqOn g h S ∧
      ∀ d, h d = 0 → g d = 0 := by
  obtain ⟨L,hL,hSL,hLO⟩ := exists_compact_between hS hO hSO
  obtain ⟨ρ,hρ,_,hρs,hρe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hS.isClosed hSL
  refine ⟨fun d => ρ d • h d, HasCompactSupport.of_support_subset_isCompact hL ?_,
    contDiff_iff_contDiffAt.mpr ?_, ?_, fun d hd => by simp [hd]⟩
  · intro d hd
    have : ρ d ≠ 0 := fun he => hd (by simp [he])
    exact interior_subset (hρs ▸ (show d ∈ Function.support ρ from this))
  · intro d
    by_cases hd : d ∈ L
    · exact hρ.contDiffAt.smul (hh.contDiffAt (hO.mem_nhds (hLO hd)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hd] with x hx
      have hz : ρ x = 0 := Function.notMem_support.mp (by
        rw [hρs]
        exact fun h => hx (interior_subset h))
      simp [hz]
  · intro d hd
    simp [(hρe d).mp hd]

variable [IsTopologicalGroup G] [CompactSpace X] (P : ProperInductionChart C i)

include P
omit [NormedSpace ℝ V] in
/-- All nonzero translated values have their inducing variables in a
single compact set independent of the two compact coordinates. -/
theorem compact_support {f : G → ℂ} (hf : HasCompactSupport f) :
    ∃ L : Set (Y × E), IsCompact L ∧ ∀ x y q, f ((C.k x)⁻¹ * C.j (y,q)) ≠ 0 → q ∈ L := by
  have hk := isCompact_range P.continuous
  refine ⟨_,P.proper.isCompact_preimage ((hk.mul hf).mul hk.inv),?_⟩
  intro x y q h
  have hm := mul_mem_mul (mul_mem_mul (mem_range_self (f := C.k) x) (subset_tsupport f h))
    (inv_mem_inv.mpr (mem_range_self (f := C.k) y))
  rw [P.factor, mul_inv_cancel_left, mul_inv_cancel_right] at hm
  exact hm

variable [IsFiniteMeasureOnCompacts η] {U W : Type*} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth ambient expression on an open neighbourhood of the actual
coordinates suffices. Encode the fixed fibre and compact coordinates in a
Euclidean space by a linear equivalence. -/
theorem nonempty_slice (e : (V × W) ≃L[ℝ] U) (c : C(X × X,W))
    {δ : Y × E → ℂ} {f : G → ℂ} (hf : HasCompactSupport f)
    {O : Set (U × E)} (hO : IsOpen O) (hm : ∀ a z t, (e (i z, c a),t) ∈ O)
    (h : U × E → ℂ) (hh : ContDiffOn ℝ ∞ h O)
    (he : ∀ x y z t, h (e (i z,c (x,y)),t) = f ((C.k x)⁻¹ * C.j (y,z,t)) * δ (z,t)) :
    Nonempty (SmoothInductionSlice U C i δ f) := by
  obtain ⟨L,hL,hs⟩ := P.compact_support hf
  let Φ : (X × X) × (Y × E) → U × E := fun r => (e (i r.2.1,c r.1),r.2.2)
  have hΦ : Continuous Φ := (e.continuous.comp
    ((P.fibre.continuous.comp continuous_snd.fst).prodMk (c.continuous.comp continuous_fst))).prodMk
      continuous_snd.snd
  have hsub : Φ '' (univ ×ˢ L) ⊆ O := by
    rintro _ ⟨⟨a,z,t⟩,_,rfl⟩
    exact hm a z t
  obtain ⟨g,hgc,hg,hEq,hz⟩ := exists_cutoff ((isCompact_univ.prod hL).image hΦ) hO hsub hh
  let A := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V W)
  let b : C(X × X,U) := ⟨fun a => e (0,c a), e.continuous.comp (continuous_const.prodMk c.continuous)⟩
  let R := (ContinuousLinearMap.fst ℝ V W).comp e.symm.toContinuousLinearMap
  refine SmoothInductionSlice.nonempty_of_extension (.const _ A) b (.const _ R) ?_ g hgc hg ?_
    (fun _ h => (P.fibre.isCompact_preimage h).measure_lt_top.ne)
  · intro a v
    change (e.symm (e (v,0))).1 = v
    rw [e.symm_apply_apply]
  · intro x y z t
    change g (e (i z,0) + e (0,c (x,y)),t) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ← he]
    by_cases ha : f ((C.k x)⁻¹ * C.j (y,z,t)) = 0
    · have hb := (he x y z t).trans (by rw [ha,zero_mul])
      exact (hz _ hb).trans hb.symm
    · exact hEq ⟨((x,y),z,t),⟨mem_univ _,hs x y _ ha⟩,rfl⟩

end ProperInductionChart
end Langlands.Analysis

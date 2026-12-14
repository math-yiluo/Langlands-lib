import Langlands.Global.FiberApproximation
import Mathlib.Topology.Separation.DisjointCover

/-! # Constructing fiber measures by testing compact open sets -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology Filter TopologicalSpace
open scoped CompactlySupported

namespace Langlands.Global.WeilSiegel

variable {X Y : Type*} [TopologicalSpace X] [T2Space X]

/-- The real indicator of a compact open subset as a compactly supported test. -/
def openFiberTest (S : Set X) (hc : IsCompact S) (ho : IsOpen S) : C_c(X, ℝ) :=
  ⟨⟨S.indicator (fun _ => 1), IsClopen.continuous_indicator ⟨hc.isClosed,ho⟩ continuous_const⟩,
    HasCompactSupport.of_support_subset_isCompact hc support_indicator_subset⟩

theorem openFiberTest_apply (S : Set X) (hc : IsCompact S) (ho : IsOpen S) (x : X) :
    openFiberTest S hc ho x = S.indicator (fun _ => (1 : ℝ)) x := rfl

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem exists_compact_open_superset {K : Set X} (hK : IsCompact K) :
    ∃ S : Set X, IsCompact S ∧ IsOpen S ∧ K ⊆ S := by
  have h (x : X) : ∃ U : Set X, IsCompact U ∧ IsOpen U ∧ x ∈ U := by
    obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
    obtain ⟨U,hU,hxU,hUC⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hx
    exact ⟨U,hC.of_isClosed_subset hU.1 hUC,hU.2,hxU⟩
  choose U hc ho hu using h
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U ho fun x _ => mem_iUnion.mpr ⟨x,hu x⟩
  exact ⟨_,t.finite_toSet.isCompact_biUnion (fun x _ => hc x),
    isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i, ht⟩

variable [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] {q : X → Y} {μ : Measure X} {ρ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure]

/-- It suffices to construct densities on compact opens of a totally disconnected space. -/
theorem hasRealTestDensity_of_compact_open (hq : Continuous q)
    (hd : ∀ (S : Set X) (hc : IsCompact S) (ho : IsOpen S),
      HasRealTestDensity q μ ρ (openFiberTest S hc ho)) (f : C_c(X, ℝ)) :
    HasRealTestDensity q μ ρ f := by
  classical
  obtain ⟨K,hK,ho,hsub⟩ := exists_compact_open_superset f.hasCompactSupport.isCompact
  have hpos : 0 ≤ openFiberTest K hK ho := by
    intro x
    change (0 : ℝ) ≤ _
    rw [openFiberTest_apply]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  apply HasRealTestDensity.of_approximation (hd K hK ho) hpos hq
  intro ε hε
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u : C(K, ℝ) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  let S := {p : ℝ × ℝ | dist p.1 p.2 < ε}
  have hS : S ∈ 𝓝ˢ (diagonal ℝ) := by
    apply (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhdsSet.mpr
    rintro ⟨x,y⟩ (rfl : x = y)
    exact (dist_self _).trans_lt hε
  obtain ⟨n,g,a,hg,ha⟩ := u.exists_finite_approximation_of_mem_nhds_diagonal hS
  let U (i : Fin n) : Set X := Subtype.val '' (g ⁻¹' {i})
  have hcU (i) : IsCompact (U i) :=
    ((isClosed_singleton.preimage hg).isCompact).image continuous_subtype_val
  have hoU (i) : IsOpen (U i) := ho.isOpenMap_subtype_val _ ((isOpen_discrete {i}).preimage hg)
  let v (i : Fin n) := a i • openFiberTest (U i) (hcU i) (hoU i)
  refine ⟨_, HasRealTestDensity.sum hq Finset.univ v (fun i _ => (hd _ _ _).smul (a i)), ?_⟩
  intro x
  rw [CompactlySupportedContinuousMap.sum_apply, openFiberTest_apply]
  have hv (i) : v i x = a i * (U i).indicator (fun _ => (1 : ℝ)) x := rfl
  by_cases hx : x ∈ K
  · let z : K := ⟨x,hx⟩
    have he (i) : x ∈ U i ↔ g z = i := by
      change z.val ∈ Subtype.val '' (g ⁻¹' {i}) ↔ z ∈ g ⁻¹' {i}
      exact Subtype.val_injective.mem_set_image
    rw [indicator_of_mem hx, mul_one, Finset.sum_eq_single (g z)]
    · rw [hv,indicator_of_mem ((he _).mpr rfl),mul_one,dist_comm]
      exact le_of_lt (ha z)
    · intro i _ hi
      rw [hv,indicator_of_notMem (mt (he i).mp (Ne.symm hi)),mul_zero]
    · simp
  · have he (i) : x ∉ U i := by
      rintro ⟨z,_,rfl⟩
      exact hx z.property
    have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx)
    simp [hv,indicator_of_notMem (he _),hz,hx]

/-- Continuous disintegration follows from densities of compact open indicators. -/
theorem exists_fiber_density_of_compact_open [SecondCountableTopology X] [LocallyCompactSpace Y]
    (hq : Continuous q) (hd : ∀ (S : Set X) (hc : IsCompact S) (ho : IsOpen S),
      HasRealTestDensity q μ ρ (openFiberTest S hc ho)) :
    ∃ ν : Y → Measure X, (∀ y, IsFiniteMeasureOnCompacts (ν y)) ∧
      HasContinuousFiberDensity q μ ρ ν :=
  exists_continuous_fiber_density hq (hasRealTestDensity_of_compact_open hq hd)

end Langlands.Global.WeilSiegel

import Langlands.Representation.RealReductive.CartanConjugationSections
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Continuity of orbital integrals on regular Cartan elements -/

open Langlands.QuotientIntegration Set Topology MeasureTheory

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- For a compact family of regular Cartan elements, a compact set of targets cuts out
a uniformly compact set of left quotient coordinates. -/
theorem exists_isCompact_cartanConjOrbit_support (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) {C : Set (R.cartanSubgroup h)} (hC : IsCompact C)
    (hreg : ∀ t ∈ C, R.IsRegular (t : G)) {K : Set R.zeroGroup} (hK : IsCompact K) :
    ∃ B : Set (LeftQuotient (R.cartanSubgroup h)), IsCompact B ∧
      ∀ t ∈ C, ∀ q, R.cartanConjOrbit hR hh (q, t) ∈ K → q ∈ B := by
  let f := R.cartanConjOrbit hR hh
  let U := R.cartanRegularConjugates h
  let Z := f '' (Prod.snd ⁻¹' C)
  let T := K ∩ Z
  have hZU : Z ⊆ U := by
    change (f '' (Prod.snd ⁻¹' C)) ⊆ R.cartanRegularConjugates h
    rw [← R.image_cartanConjOrbit_regular hR hh]
    exact image_mono fun p hp => hreg p.2 hp
  have hT : IsCompact T := hK.inter_right (R.isClosed_image_cartanConjOrbit_of_compact hR hh hC hreg)
  have hTU : T ⊆ range (Subtype.val : U → R.zeroGroup) := by
    rw [Subtype.range_coe]
    exact inter_subset_right.trans hZU
  have hT' : IsCompact (Subtype.val ⁻¹' T : Set U) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hT hTU
  let V := (U.restrictPreimage f) ⁻¹' (Subtype.val ⁻¹' T : Set U)
  have hV : IsCompact V := (R.isProperMap_cartanConjOrbit_regular hR hh).isCompact_preimage hT'
  let π := fun p : f ⁻¹' U => p.val.1
  refine ⟨π '' V, hV.image (continuous_fst.comp continuous_subtype_val), ?_⟩
  intro t ht q hq
  have hZ : f (q, t) ∈ Z := ⟨(q, t), ht, rfl⟩
  exact ⟨⟨(q, t), hZU hZ⟩, ⟨hq, hZ⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace (LeftQuotient (R.cartanSubgroup h))]
  [BorelSpace (LeftQuotient (R.cartanSubgroup h))]
  (ν : Measure (LeftQuotient (R.cartanSubgroup h))) [IsFiniteMeasureOnCompacts ν]

/-- Against a continuous compactly supported test, integration on the left quotient
with a fixed locally finite measure is continuous on the regular part of the Cartan. -/
theorem continuousAt_integral_cartanConjOrbit (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) {F : R.zeroGroup → E} (hF : Continuous F)
    (hFc : HasCompactSupport F) {t : R.cartanSubgroup h} (ht : R.IsRegular (t : G)) :
    ContinuousAt (fun s => ∫ q, F (R.cartanConjOrbit hR hh (q, s)) ∂ν) t := by
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : LocallyCompactSpace (R.cartanSubgroup h) := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have hs : IsOpen {s : R.cartanSubgroup h | R.IsRegular (s : G)} :=
    R.isOpen_regularZeroGroup.preimage continuous_subtype_val
  obtain ⟨C, hC, hCt, hCr⟩ := exists_compact_subset hs ht
  obtain ⟨B, hB, hCB⟩ := R.exists_isCompact_cartanConjOrbit_support hR hh hC
    (fun s hsC => hCr hsC) hFc
  have hcont : Continuous fun p : R.cartanSubgroup h × LeftQuotient (R.cartanSubgroup h) =>
      F (R.cartanConjOrbit hR hh (p.2, p.1)) :=
    hF.comp ((R.continuous_cartanConjOrbit hR hh).comp continuous_swap)
  have hhC : ContinuousOn (fun s => ∫ q, F (R.cartanConjOrbit hR hh (q, s)) ∂ν) C :=
    continuousOn_integral_of_compact_support hB hcont.continuousOn (fun s q hsC hq => by
      by_contra hqF
      exact hq (hCB s hsC q (subset_tsupport _ hqF)))
  exact hhC.continuousAt (mem_interior_iff_mem_nhds.mp hCt)

end Langlands.RealReductive.RealReductiveGroup

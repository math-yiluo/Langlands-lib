import Langlands.Analysis.Local.OpenHomWeilProjection
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Level normalization of a Weil projection and of its subgroup restriction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]

/-- The positive compact used to give a compact open subgroup volume one. -/
def levelPositiveCompact (L : Subgroup D) (ho : IsOpen (L : Set D))
    (hc : IsCompact (L : Set D)) : PositiveCompacts D :=
  ⟨⟨L, hc⟩, by rw [ho.interior_eq]; exact ⟨1, L.one_mem⟩⟩

variable (q : G →* D) (J : Subgroup G) (μG : Measure G)
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant]

/-- Normalize the target on a compact open subgroup and choose the kernel measure
by the Weil formula. -/
theorem exists_levelWeilProjection
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    (hJ : J = q.ker) (hq : Continuous q) (hs : Function.Surjective q)
    (L : Subgroup D) (ho : IsOpen (L : Set D)) (hc : IsCompact (L : Set D)) :
    ∃ (μD : Measure D) (μJ : Measure J) (_ : μD.IsHaarMeasure) (_ : μJ.IsHaarMeasure)
      (_ : μJ.IsMulRightInvariant), μD (L : Set D) = 1 ∧ IsWeilProjection q J μG μD μJ := by
  let μD := haarMeasure (levelPositiveCompact L ho hc)
  obtain ⟨μJ, hi, hr, hp⟩ := exists_isWeilProjection q J μG μD hJ hq
    (q.isOpenMap_of_sigmaCompact hs hq) hs
  exact ⟨μD, μJ, inferInstance, hi, hr, haarMeasure_self, hp⟩

/-- For the restriction to `T`, the normalizing level in the target is the
intersection of `L` with the image of `T`. -/
theorem exists_imageWeilProjection (T : Subgroup G) (μT : Measure T)
    [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient (J.subgroupOf T))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
    (hJ : J = q.ker) (hq : Continuous q) (hT : IsClosed (T : Set G))
    (hY : IsClosed (T.map q : Set D)) (L : Subgroup D) (ho : IsOpen (L : Set D))
    (hc : IsCompact (L : Set D)) :
    ∃ (μY : Measure (T.map q)) (μS : Measure (J.subgroupOf T)) (_ : μY.IsHaarMeasure)
      (_ : μS.IsHaarMeasure) (_ : μS.IsMulRightInvariant),
      μY (L.subgroupOf (T.map q) : Set (T.map q)) = 1 ∧
      IsWeilProjection (q.subgroupMap T) (J.subgroupOf T) μT μY μS := by
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : LocallyCompactSpace (T.map q) := hY.locallyCompactSpace
  have : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (T.map q) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine exists_levelWeilProjection (q.subgroupMap T) (J.subgroupOf T) μT ?_
    ((hq.comp continuous_subtype_val).subtype_mk _) (q.subgroupMap_surjective T) _
    (ho.preimage continuous_subtype_val) (hY.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
  rw [hJ]
  ext t
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
  rfl

/-- An isomorphism of closed subgroups transports a two-sided Haar measure to
one admitting a compatible quotient measure. -/
theorem exists_compatible_map_equiv {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    (hJ : IsClosed (J : Set G)) (e : S ≃ₜ* J) (μS : Measure S)
    [μS.IsHaarMeasure] [μS.IsMulRightInvariant] :
    ∃ (μJ : Measure J) (_ : μJ.IsHaarMeasure) (_ : μJ.IsMulRightInvariant)
      (ω : Measure (LeftQuotient J)), MeasurePreserving e μS μJ ∧ IsCompatible J μG μJ ω := by
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hi := e.isHaarMeasure_map μS
  have hr := isMulRightInvariant_map e μS
  obtain ⟨ω, hω⟩ := compatibleMeasureExists J hJ μG (μS.map e)
  exact ⟨_, hi, hr, ω, ⟨e.continuous.measurable, rfl⟩, hω⟩

end Langlands.QuotientIntegration

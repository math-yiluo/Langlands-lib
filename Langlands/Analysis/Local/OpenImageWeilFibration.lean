import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.Local.OpenImageCountCovolume
import Langlands.Analysis.Local.OpenHomWeilNormalization

/-! # Weil measures for a counting covolume over an open image -/

noncomputable section

open private discrete_subgroupOf from Langlands.Analysis.Local.CountQuotientFibration

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Topology

/-- Counting measure on a discrete subgroup of a second-countable locally
compact Hausdorff group with two-sided Haar measure admits a compatible
quotient measure. -/
theorem compatibleMeasureExists_counting
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient Γ), IsCompatible Γ μ Measure.count ν := by
  have : SecondCountableTopology Γ :=
    TopologicalSpace.Subtype.secondCountableTopology (Γ : Set G)
  have : (Measure.count : Measure Γ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete
      open_pos := fun _ _ hS => Measure.count_ne_zero hS }
  exact compatibleMeasureExists Γ Subgroup.isClosed_of_discreteTopology μ Measure.count

/-- Haar measure on the preimage of a discrete subgroup, normalized to
restrict to the prescribed kernel Haar measure. -/
def preimageHaarMeasure
    {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group D] [TopologicalSpace D] (q : G →* D) (Δ : Subgroup D) [DiscreteTopology Δ]
    [LocallyCompactSpace (Δ.comap q)] [SecondCountableTopology (Δ.comap q)]
    [MeasurableSpace (Δ.comap q)] [BorelSpace (Δ.comap q)]
    [LocallyCompactSpace q.ker] [SecondCountableTopology q.ker]
    [MeasurableSpace q.ker] [BorelSpace q.ker] (hq : Continuous q)
    (μK : Measure q.ker) [μK.IsHaarMeasure] : Measure (Δ.comap q) :=
  haarRescaleAtOpenEmbedding (Subgroup.inclusion (q.ker_le_comap Δ))
    (isOpenEmbedding_kerInComap q Δ hq) Measure.haar μK

section Fibration

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (f : G →* D) (Γ : Subgroup G) (Δ : Subgroup D)
  [DiscreteTopology Γ] [DiscreteTopology Δ]
  [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace Δ] [BorelSpace Δ]
  [MeasurableSpace f.range] [BorelSpace f.range]
  [MeasurableSpace f.rangeRestrict.ker] [BorelSpace f.rangeRestrict.ker]
  [MeasurableSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [BorelSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  [MeasurableSpace (LeftQuotient f.rangeRestrict.ker)]
  [BorelSpace (LeftQuotient f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  {μG : Measure G} [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  {μD : Measure D} [μD.IsHaarMeasure]
  {μK : Measure f.rangeRestrict.ker} [μK.IsHaarMeasure] [μK.IsMulRightInvariant]
  {νΓ : Measure (LeftQuotient Γ)} {νΔ : Measure (LeftQuotient Δ)}
  {νK : Measure (LeftQuotient f.rangeRestrict.ker)}
  {νΓK : Measure (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))}

local notation "J" => MonoidHom.range f
local notation "q" => MonoidHom.rangeRestrict f
local notation "j" => Subgroup.subtype J
local notation "ΔJ" => Subgroup.comap j Δ
local notation "K" => MonoidHom.ker q
local notation "H" => Subgroup.comap q ΔJ
local notation "K₀" => Subgroup.subgroupOf K H
local notation "ΓK" => Γ.subgroupOf K
local notation "ΓH" => Γ.subgroupOf H
local notation "ι" => Subgroup.inclusion (MonoidHom.ker_le_comap q ΔJ : K ≤ H)

/-- Given the quotient normalization along the kernel, the remaining Weil
measures for the open-image covolume formula exist for two-sided Haar
measures on the source and an abelian target. -/
theorem IsCompatible.measure_univ_count_openImage_of_kernel
    (hf : Continuous f) (hopen : IsOpenMap f) (hΓ : Γ.map f = Δ ⊓ J)
    (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ)
    (hνΔ : IsCompatible Δ μD Measure.count νΔ)
    (hνK : IsCompatible K μG μK νK)
    (hνΓK : IsCompatible ΓK μK Measure.count νΓK)
    (hD : νK.map (leftQuotientDescendHom q K le_rfl) = μD.comap j) :
    νΓ Set.univ = νΓK Set.univ * νΔ Set.univ := by
  have hq : Continuous q := hf.subtype_mk _
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage hq
  have hΔ : IsClosed (Δ : Set D) := Subgroup.isClosed_of_discreteTopology
  have hH : IsClosed (H : Set G) := hΔ.preimage hf
  have hK₀ : IsClosed (K₀ : Set H) := hK.preimage continuous_subtype_val
  have hj : IsOpenEmbedding (j : J → D) := isOpenEmbedding_rangeSubtype f hopen
  have : LocallyCompactSpace J := hj.locallyCompactSpace
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : LocallyCompactSpace K₀ := hK₀.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set D)
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology K₀ :=
    TopologicalSpace.Subtype.secondCountableTopology (K₀ : Set H)
  have : DiscreteTopology ΔJ := discrete_subgroupOf Δ J
  have : DiscreteTopology ΓH := discrete_subgroupOf Γ H
  let : MeasurableSpace (LeftQuotient ΔJ) := borel (LeftQuotient ΔJ)
  let : BorelSpace (LeftQuotient ΔJ) := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient ΓH) := borel (LeftQuotient ΓH)
  let : BorelSpace (LeftQuotient ΓH) := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient K₀) := borel (LeftQuotient K₀)
  let : BorelSpace (LeftQuotient K₀) := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient H) := borel (LeftQuotient H)
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  have : (μD.comap j).IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μD hj
  have : (μD.comap j).IsMulRightInvariant := ⟨fun d => by
    simpa only [mul_comm d] using map_mul_left_eq_self (μD.comap j) d⟩
  obtain ⟨νΔJ, hνΔJ⟩ := compatibleMeasureExists_counting ΔJ (μD.comap j)
  have : Subgroup.Normal H := (show Subgroup.Normal ΔJ from inferInstance).comap q
  let η : Measure H := Measure.haar
  have : η.IsMulRightInvariant := isMulRightInvariant_closedNormalSubgroup H hH μG η
  have hι : IsOpenEmbedding (ι : K → H) := isOpenEmbedding_kerInComap q ΔJ hq
  let μH := preimageHaarMeasure q ΔJ hq μK
  have : μH.IsHaarMeasure :=
    isHaarMeasure_haarRescaleAtOpenEmbedding ι hι η μK
  have : μH.IsMulRightInvariant :=
    isMulRightInvariant_haarRescaleAtOpenEmbedding ι hι η μK
  have hμH : μH.comap ι = μK := comap_haarRescaleAtOpenEmbedding ι hι η μK
  obtain ⟨νΓH, hνΓH⟩ := compatibleMeasureExists_counting ΓH μH
  obtain ⟨νH, hνH⟩ := compatibleMeasureExists H hH μG μH
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (MonoidHom.ker_le_comap q ΔJ)
  have : (kernelPreimageMeasure q ΔJ μK).IsHaarMeasure :=
    IsHaarMeasure.comap (mH := inferInstance) (f := e.toMonoidHom) μK
      e.toHomeomorph.isOpenEmbedding
  obtain ⟨νK₀, hνK₀⟩ := compatibleMeasureExists K₀ hK₀ μH (kernelPreimageMeasure q ΔJ μK)
  exact IsCompatible.measure_univ_count_openImage f Γ Δ hf hopen hΓ hcover hμH
    hνΓ hνΔ hνΔJ hνΓK hνΓH hνK hνK₀ hνH hD

end Fibration

end Langlands.QuotientIntegration

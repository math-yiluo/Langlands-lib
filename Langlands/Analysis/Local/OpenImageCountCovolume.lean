import Langlands.Analysis.Local.CountQuotientFibration

/-! # Counting covolumes over an open image -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Topology

section Range

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
  (f : G →* D)

/-- The range of an open homomorphism embeds as an open subgroup of the target. -/
theorem isOpenEmbedding_rangeSubtype (hopen : IsOpenMap f) :
    IsOpenEmbedding (f.range.subtype : f.range → D) := by
  have hr : IsOpen (f.range : Set D) := by
    rw [MonoidHom.coe_range, ← Set.image_univ]
    exact hopen _ isOpen_univ
  exact hr.isOpenEmbedding_subtypeVal

omit [TopologicalSpace G] [TopologicalSpace D] in
private theorem rangeSubtype_meets_cosets (Δ : Subgroup D)
    (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ) (y : D) :
    ∃ z : f.range, y * (f.range.subtype z)⁻¹ ∈ Δ := by
  obtain ⟨x, hx⟩ := hcover y
  exact ⟨f.rangeRestrict x, hx⟩

/-- The inclusion of the open range of `f` induces a homeomorphism of left
quotients when the range meets every coset of `Δ`. -/
def leftQuotientRangeHomeomorph [IsTopologicalGroup D] (Δ : Subgroup D)
    (hopen : IsOpenMap f) (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ) :
    LeftQuotient (Δ.comap f.range.subtype) ≃ₜ LeftQuotient Δ :=
  let hj := isOpenEmbedding_rangeSubtype f hopen
  leftQuotientHomeomorphOfOpenHom f.range.subtype (Δ.comap f.range.subtype) Δ rfl
    hj.continuous hj.isOpenMap (rangeSubtype_meets_cosets f Δ hcover)

omit [TopologicalSpace G] [TopologicalSpace D] in
private theorem map_rangeRestrict_eq_subgroupOf (Γ : Subgroup G) (Δ : Subgroup D)
    (hΓ : Γ.map f = Δ ⊓ f.range) :
    Γ.map f.rangeRestrict = Δ.subgroupOf f.range := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hfx : f x ∈ Δ ⊓ f.range := hΓ ▸ Subgroup.mem_map_of_mem f hx
    exact hfx.1
  · intro hy
    have hy' : (y : D) ∈ Δ ⊓ f.range := ⟨hy, y.property⟩
    obtain ⟨x, hx, hxy⟩ := hΓ.symm ▸ hy'
    exact ⟨x, hx, Subtype.ext hxy⟩

end Range

section Fibration

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (f : G →* D) (Γ : Subgroup G) (Δ : Subgroup D) [DiscreteTopology Γ] [DiscreteTopology Δ]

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

variable [MeasurableSpace f.range] [BorelSpace f.range]
  [MeasurableSpace (Δ.comap f.range.subtype)] [BorelSpace (Δ.comap f.range.subtype)]
  [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace Δ] [BorelSpace Δ]
  [MeasurableSpace f.rangeRestrict.ker] [BorelSpace f.rangeRestrict.ker]
  [MeasurableSpace (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))]
  [BorelSpace (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))]
  [MeasurableSpace (f.rangeRestrict.ker.subgroupOf
    (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  [BorelSpace (f.rangeRestrict.ker.subgroupOf
    (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  [MeasurableSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [BorelSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [MeasurableSpace (Γ.subgroupOf (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  [BorelSpace (Γ.subgroupOf (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  [MeasurableSpace (LeftQuotient (Δ.comap f.range.subtype))]
  [BorelSpace (LeftQuotient (Δ.comap f.range.subtype))]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  [MeasurableSpace (LeftQuotient
    (Γ.subgroupOf (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))]
  [BorelSpace (LeftQuotient
    (Γ.subgroupOf (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))]
  [MeasurableSpace (LeftQuotient f.rangeRestrict.ker)]
  [BorelSpace (LeftQuotient f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient (f.rangeRestrict.ker.subgroupOf
    (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))]
  [BorelSpace (LeftQuotient (f.rangeRestrict.ker.subgroupOf
    (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))]
  [MeasurableSpace (LeftQuotient (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  [BorelSpace (LeftQuotient (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μD : Measure D} [IsFiniteMeasureOnCompacts μD]
  {μK : Measure f.rangeRestrict.ker} [μK.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μK]
  [μK.IsOpenPosMeasure]
  {μH : Measure (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))}
  [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {νΓ : Measure (LeftQuotient Γ)} {νΔ : Measure (LeftQuotient Δ)}
  {νΔJ : Measure (LeftQuotient (Δ.comap f.range.subtype))}
  {νΓK : Measure (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))}
  {νΓH : Measure (LeftQuotient
    (Γ.subgroupOf (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))}
  {νK : Measure (LeftQuotient f.rangeRestrict.ker)}
  {νK₀ : Measure (LeftQuotient (f.rangeRestrict.ker.subgroupOf
    (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype))))}
  {νH : Measure (LeftQuotient (Subgroup.comap f.rangeRestrict (Δ.comap f.range.subtype)))}

/-- When the open image meets every coset of `Δ`, the counting covolume
factors through the whole target quotient with its counting normalization. -/
theorem IsCompatible.measure_univ_count_openImage
    (hf : Continuous f) (hopen : IsOpenMap f) (hΓ : Γ.map f = Δ ⊓ J)
    (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ)
    (hμH : μH.comap ι = μK)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ)
    (hνΔ : IsCompatible Δ μD Measure.count νΔ)
    (hνΔJ : IsCompatible ΔJ (μD.comap j) Measure.count νΔJ)
    (hνΓK : IsCompatible ΓK μK Measure.count νΓK)
    (hνΓH : IsCompatible ΓH μH Measure.count νΓH)
    (hνK : IsCompatible K μG μK νK)
    (hνK₀ : IsCompatible K₀ μH (kernelPreimageMeasure q ΔJ μK) νK₀)
    (hνH : IsCompatible H μG μH νH)
    (hD : νK.map (leftQuotientDescendHom q K le_rfl) = μD.comap j) :
    νΓ Set.univ = νΓK Set.univ * νΔ Set.univ := by
  have hj : IsOpenEmbedding (j : J → D) := isOpenEmbedding_rangeSubtype f hopen
  have : LocallyCompactSpace J := hj.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set D)
  have : DiscreteTopology ΔJ := by
    apply SetLike.isDiscrete_iff_discreteTopology.mp
    exact (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Δ›).preimage
      continuous_subtype_val.continuousOn Subtype.val_injective
  have : IsFiniteMeasureOnCompacts (μD.comap j) :=
    IsFiniteMeasureOnCompacts.comap' μD hj.continuous hj.measurableEmbedding
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete⟩
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ΔJ) :=
    ⟨fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete⟩
  have : (Measure.count : Measure ΔJ).IsOpenPosMeasure :=
    ⟨fun _ _ hS => Measure.count_ne_zero hS⟩
  have htransport := IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq j Δ hj
    (rangeSubtype_meets_cosets f Δ hcover)
    Subgroup.isClosed_of_discreteTopology rfl (comap_count_subgroupComap j Δ hj) hνΔJ hνΔ
  let e := leftQuotientRangeHomeomorph f Δ hopen hcover
  have hm : Measurable (e : LeftQuotient ΔJ → LeftQuotient Δ) := e.continuous.measurable
  change νΔJ.map (e : LeftQuotient ΔJ → LeftQuotient Δ) = νΔ at htransport
  have hmass : νΔJ Set.univ = νΔ Set.univ := by
    rw [← htransport, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  have hq : Continuous q := hf.subtype_mk _
  rw [IsCompatible.measure_univ_count_fibration q ΔJ Γ hq
    (map_rangeRestrict_eq_subgroupOf f Γ Δ hΓ) hμH
    hνΓ hνΔJ hνΓK hνΓH hνK hνK₀ hνH hD, hmass]

end Fibration

end Langlands.QuotientIntegration

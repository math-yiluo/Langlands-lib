import Langlands.Analysis.Local.QuotientHaarMassInStages
import Langlands.Analysis.Local.OpenKernelQuotientCount
import Langlands.Analysis.Local.OpenHomQuotientHaar
import Langlands.Analysis.Local.QuotientHaarInStages

/-! # Quotient masses in stages over a discrete subgroup of the target -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Topology

private theorem count_finiteOnCompacts {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    IsFiniteMeasureOnCompacts (Measure.count : Measure X) :=
  ⟨fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete⟩

private theorem discrete_subgroupOf {G : Type*} [Group G] [TopologicalSpace G]
    (Γ L : Subgroup G) [DiscreteTopology Γ] : DiscreteTopology (Γ.subgroupOf L) := by
  apply SetLike.isDiscrete_iff_discreteTopology.mp
  exact (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective

section Inner

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group D] [TopologicalSpace D] [T2Space D]
  (f : G →* D) (Δ : Subgroup D) (Γ : Subgroup G) [DiscreteTopology Δ] [DiscreteTopology Γ]

local notation "K" => f.ker
local notation "H" => Δ.comap f
local notation "ΓK" => Γ.subgroupOf f.ker
local notation "ΓH" => Γ.subgroupOf (Δ.comap f)
local notation "j" => f.ker.inclusion (f.ker_le_comap Δ)

variable [MeasurableSpace f.ker] [BorelSpace f.ker]
  [MeasurableSpace (Δ.comap f)] [BorelSpace (Δ.comap f)]
  [MeasurableSpace (Γ.subgroupOf f.ker)] [BorelSpace (Γ.subgroupOf f.ker)]
  [MeasurableSpace (Γ.subgroupOf (Δ.comap f))] [BorelSpace (Γ.subgroupOf (Δ.comap f))]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.ker))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf f.ker))]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf (Δ.comap f)))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf (Δ.comap f)))]
  {μK : Measure f.ker} [IsFiniteMeasureOnCompacts μK]
  {μH : Measure (Δ.comap f)} [IsFiniteMeasureOnCompacts μH]
  {νΓK : Measure (LeftQuotient (Γ.subgroupOf f.ker))}
  {νΓH : Measure (LeftQuotient (Γ.subgroupOf (Δ.comap f)))}

/-- If representatives in `Γ` lift the values on the preimage of a discrete
subgroup, restriction along the open kernel identifies the two
counting-normalized quotient masses. -/
theorem IsCompatible.measure_univ_count_kernel_of_lifts
    (hf : Continuous f) (hΔ : IsClosed (Δ : Set D))
    (hlift : ∀ y : H, ∃ z : Γ, f z = f y)
    (hμ : μH.comap j = μK)
    (hνΓK : IsCompatible ΓK μK Measure.count νΓK)
    (hνΓH : IsCompatible ΓH μH Measure.count νΓH) :
    νΓH Set.univ = νΓK Set.univ := by
  have : LocallyCompactSpace K := (isClosed_singleton.preimage hf).locallyCompactSpace
  have : LocallyCompactSpace H := (hΔ.preimage hf).locallyCompactSpace
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : DiscreteTopology ΓK := discrete_subgroupOf Γ K
  have : DiscreteTopology ΓH := discrete_subgroupOf Γ H
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ΓK) := count_finiteOnCompacts
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ΓH) := count_finiteOnCompacts
  have : (Measure.count : Measure ΓK).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hj := isOpenEmbedding_kerInComap f Δ hf
  have hcover : ∀ y : H, ∃ x : K, y * (j x)⁻¹ ∈ ΓH := by
    intro y
    obtain ⟨z, hz⟩ := hlift y
    let x : K :=
      ⟨(z : G)⁻¹ * y, by simp only [MonoidHom.mem_ker, map_mul, map_inv, hz, inv_mul_cancel]⟩
    refine ⟨x, ?_⟩
    change (y : G) * ((z : G)⁻¹ * y)⁻¹ ∈ Γ
    simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using z.property
  let _ : MeasurableSpace ((ΓH).comap j) := ‹MeasurableSpace ΓK›
  have : BorelSpace ((ΓH).comap j) := ‹BorelSpace ΓK›
  let _ : MeasurableSpace (LeftQuotient ((ΓH).comap j)) := ‹MeasurableSpace (LeftQuotient ΓK)›
  have : BorelSpace (LeftQuotient ((ΓH).comap j)) := ‹BorelSpace (LeftQuotient ΓK)›
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ((ΓH).comap j)) :=
    ‹IsFiniteMeasureOnCompacts (Measure.count : Measure ΓK)›
  have : (Measure.count : Measure ((ΓH).comap j)).IsOpenPosMeasure :=
    ‹(Measure.count : Measure ΓK).IsOpenPosMeasure›
  have hν := IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq j ΓH hj hcover
    Subgroup.isClosed_of_discreteTopology hμ (comap_count_subgroupComap j ΓH hj) hνΓK hνΓH
  let e := leftQuotientHomeomorphOfOpenHom j ΓK ΓH rfl hj.continuous hj.isOpenMap hcover
  have he : Measurable (e : LeftQuotient ΓK → LeftQuotient ΓH) := e.continuous.measurable
  change νΓK.map (e : LeftQuotient ΓK → LeftQuotient ΓH) = νΓH at hν
  rw [← hν, Measure.map_apply he MeasurableSet.univ, Set.preimage_univ]

end Inner

section KernelMeasure

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D]
  (f : G →* D) (Δ : Subgroup D)
  [MeasurableSpace f.ker] [MeasurableSpace (f.ker.subgroupOf (Δ.comap f))]
  (μK : Measure f.ker)

local notation "K₀" => f.ker.subgroupOf (Δ.comap f)
local notation "eK" =>
  HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (f.ker_le_comap Δ)

/-- `Measure.comap` along the canonical equivalence from the copy of the kernel
inside the preimage to the kernel. With Borel structures on both carriers,
this transports the kernel measure to its copy. -/
def kernelPreimageMeasure : Measure K₀ :=
  μK.comap (eK : K₀ → f.ker)

variable [BorelSpace f.ker] [BorelSpace (f.ker.subgroupOf (Δ.comap f))]

instance isMulRightInvariant_kernelPreimageMeasure [MeasurableMul f.ker]
    [MeasurableMul (f.ker.subgroupOf (Δ.comap f))] [μK.IsMulRightInvariant] :
    (kernelPreimageMeasure f Δ μK).IsMulRightInvariant :=
  IsMulRightInvariant.comap (f := (eK).toMonoidHom) μK
    (eK).toHomeomorph.toMeasurableEquiv.measurableEmbedding

instance isFiniteMeasureOnCompacts_kernelPreimageMeasure [IsFiniteMeasureOnCompacts μK] :
    IsFiniteMeasureOnCompacts (kernelPreimageMeasure f Δ μK) :=
  IsFiniteMeasureOnCompacts.comap' μK (eK).continuous
    (eK).toHomeomorph.toMeasurableEquiv.measurableEmbedding

instance isOpenPosMeasure_kernelPreimageMeasure [μK.IsOpenPosMeasure] :
    (kernelPreimageMeasure f Δ μK).IsOpenPosMeasure :=
  IsOpenPosMeasure.comap μK (eK).toHomeomorph.isOpenEmbedding

end KernelMeasure

section Fibration

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (f : G →* D) (Δ : Subgroup D) (Γ : Subgroup G)
  [DiscreteTopology Δ] [DiscreteTopology Γ]

local notation "K" => f.ker
local notation "H" => Δ.comap f
local notation "K₀" => f.ker.subgroupOf (Δ.comap f)
local notation "ΓK" => Γ.subgroupOf f.ker
local notation "ΓH" => Γ.subgroupOf (Δ.comap f)
local notation "j" => f.ker.inclusion (f.ker_le_comap Δ)
local notation "eK" =>
  HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (f.ker_le_comap Δ)

variable [MeasurableSpace f.ker] [BorelSpace f.ker]
  [MeasurableSpace (Δ.comap f)] [BorelSpace (Δ.comap f)]
  [MeasurableSpace (f.ker.subgroupOf (Δ.comap f))] [BorelSpace (f.ker.subgroupOf (Δ.comap f))]
  [MeasurableSpace Δ] [BorelSpace Δ] [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSpace (Γ.subgroupOf f.ker)] [BorelSpace (Γ.subgroupOf f.ker)]
  [MeasurableSpace (Γ.subgroupOf (Δ.comap f))] [BorelSpace (Γ.subgroupOf (Δ.comap f))]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.ker))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf f.ker))]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf (Δ.comap f)))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf (Δ.comap f)))]
  [MeasurableSpace (LeftQuotient f.ker)] [BorelSpace (LeftQuotient f.ker)]
  [MeasurableSpace (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))]
  [BorelSpace (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))]
  [MeasurableSpace (LeftQuotient (Δ.comap f))] [BorelSpace (LeftQuotient (Δ.comap f))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μD : Measure D} [IsFiniteMeasureOnCompacts μD]
  {μK : Measure f.ker} [μK.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μK] [μK.IsOpenPosMeasure]
  {μH : Measure (Δ.comap f)} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {νΓ : Measure (LeftQuotient Γ)} {νΔ : Measure (LeftQuotient Δ)}
  {νΓK : Measure (LeftQuotient (Γ.subgroupOf f.ker))}
  {νΓH : Measure (LeftQuotient (Γ.subgroupOf (Δ.comap f)))}
  {νK : Measure (LeftQuotient f.ker)}
  {νK₀ : Measure (LeftQuotient (f.ker.subgroupOf (Δ.comap f)))}
  {νH : Measure (LeftQuotient (Δ.comap f))}

/-- The counting-normalized covolume of `Γ` factors into the covolume
in the kernel and the covolume of its image `Δ`, with the Weil
normalization on the kernel and on the target of the homomorphism. -/
theorem IsCompatible.measure_univ_count_fibration
    (hf : Continuous f) (hΓ : Γ.map f = Δ)
    (hμH : μH.comap j = μK)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ)
    (hνΔ : IsCompatible Δ μD Measure.count νΔ)
    (hνΓK : IsCompatible ΓK μK Measure.count νΓK)
    (hνΓH : IsCompatible ΓH μH Measure.count νΓH)
    (hνK : IsCompatible K μG μK νK)
    (hνK₀ : IsCompatible K₀ μH (kernelPreimageMeasure f Δ μK) νK₀)
    (hνH : IsCompatible H μG μH νH)
    (hD : νK.map (leftQuotientDescendHom f K le_rfl) = μD) :
    νΓ Set.univ = νΓK Set.univ * νΔ Set.univ := by
  have hΔ : IsClosed (Δ : Set D) := Subgroup.isClosed_of_discreteTopology
  have hH : IsClosed (H : Set G) := hΔ.preimage hf
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hΓc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hΓH : Γ ≤ H := Subgroup.map_le_iff_le_comap.mp hΓ.le
  have hlift : ∀ y : H, ∃ z : Γ, f z = f y := by
    intro y
    have hy : f y ∈ Γ.map f := hΓ.symm ▸ y.property
    obtain ⟨z, hz, hzy⟩ := hy
    exact ⟨⟨z, hz⟩, hzy⟩
  have hΓK := IsCompatible.measure_univ_count_kernel_of_lifts f Δ Γ hf hΔ hlift hμH hνΓK hνΓH
  have : DiscreteTopology ΓH := discrete_subgroupOf Γ H
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) := count_finiteOnCompacts
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ΓH) := count_finiteOnCompacts
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) := count_finiteOnCompacts
  have : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have : (Measure.count : Measure Δ).IsOpenPosMeasure := ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  let eΓ := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hΓH
  have hμΓ : Measure.map (eΓ : ΓH → Γ) Measure.count = Measure.count := by
    ext S hS
    have hm : Measurable (eΓ : ΓH → Γ) := eΓ.continuous.measurable
    rw [Measure.map_apply hm hS, Measure.count_apply (hm hS), Measure.count_apply hS,
      Set.encard_preimage_of_bijective eΓ.bijective]
  have hstages := IsCompatible.measure_univ_stages_of_haar hΓc hH hΓH hμΓ hνΓ hνH hνΓH
  let fΔ := f.subgroupComap Δ
  have hfΔ : Continuous fΔ := (hf.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective fΔ := by
    intro d
    have hd : (d : D) ∈ Γ.map f := hΓ.symm ▸ d.property
    obtain ⟨z, hz, hzd⟩ := hd
    exact ⟨⟨z, hΓH hz⟩, Subtype.ext hzd⟩
  have : Countable Δ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let e := eK
  have he : MeasurableEmbedding (e : K₀ → K) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hμK : Measure.map (e : K₀ → K) (kernelPreimageMeasure f Δ μK) = μK := by
    change (μK.comap (e : K₀ → K)).map e = μK
    rw [he.map_comap, e.surjective.range_eq, Measure.restrict_univ]
  have hι : μH.comap (Subtype.val : K₀ → H) = kernelPreimageMeasure f Δ μK := by
    have hj := (isOpenEmbedding_kerInComap f Δ hf).measurableEmbedding
    have hcomp : (j : K → H) ∘ (e : K₀ → K) = Subtype.val := funext fun _ => rfl
    change μH.comap (Subtype.val : K₀ → H) = μK.comap (e : K₀ → K)
    rw [← hμH,
      Measure.comap_comap (fun _ hs => he.measurableSet_image.mpr hs)
        hj.injective (fun _ hs => hj.measurableSet_image.mpr hs), hcomp]
  have hδ := IsCompatible.map_leftQuotientDescendHom_eq_count fΔ
    (ker_subgroupComap_eq f Δ).symm hfΔ hs hι hνK₀
  have houter := IsCompatible.measure_univ_comap_eq_of_kernel f Δ hf hΔ hμK
    hνK hνK₀ hνH hνΔ hD hδ
  rw [hstages, hΓK, houter]

end Fibration

end Langlands.QuotientIntegration

import Langlands.Analysis.Local.OpenImageWeilFibration

/-! # Kernel Weil data for counting covolumes -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Topology

section RightInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Γ : Subgroup G} [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  {μ : Measure G} [μ.Regular] {η : Measure Γ} [η.IsMulRightInvariant]
  {ν : Measure (LeftQuotient Γ)}

/-- Ambient right invariance follows from the Weil formula and right invariance
of the compatible quotient measure. -/
theorem IsCompatible.isMulRightInvariant (hν : IsCompatible Γ μ η ν) :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  let e := Homeomorph.mulRight g
  change μ.map e = μ
  have : (μ.map e).Regular := Measure.Regular.map e
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  change (∫ x, φ x ∂μ.map e.toMeasurableEquiv) = ∫ x, φ x ∂μ
  rw [integral_map_equiv e.toMeasurableEquiv (fun x => φ x)]
  change (∫ x, compactRightTranslate g φ x ∂μ) = ∫ x, φ x ∂μ
  rw [← hν.integral_quotientAverageReal (compactRightTranslate g φ)
    (compactRightTranslate g φ).continuous (compactRightTranslate g φ).hasCompactSupport,
    ← hν.integral_quotientAverageReal φ φ.continuous φ.hasCompactSupport]
  change (∫ x, quotientAverageReal Γ η (fun y => φ (y * g)) x ∂ν) =
    ∫ x, quotientAverageReal Γ η φ x ∂ν
  simp_rw [← quotientAverageReal_rightTranslate Γ η]
  exact (hν.right_invariant g).integral_comp
    (rightTranslate Γ g).toMeasurableEquiv.measurableEmbedding _

end RightInvariance

section Kernel

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (f : G →* D) (Γ : Subgroup G)
  [MeasurableSpace f.range] [BorelSpace f.range]
  [MeasurableSpace f.rangeRestrict.ker] [BorelSpace f.rangeRestrict.ker]
  [MeasurableSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [BorelSpace (Γ.subgroupOf f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient f.rangeRestrict.ker)]
  [BorelSpace (LeftQuotient f.rangeRestrict.ker)]
  [MeasurableSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]
  [BorelSpace (LeftQuotient (Γ.subgroupOf f.rangeRestrict.ker))]

local notation "q" => MonoidHom.rangeRestrict f
local notation "K" => MonoidHom.ker q
local notation "ΓK" => Γ.subgroupOf K

/-- Kernel Haar measure with the Weil normalization prescribed by Haar on the
target, and the compatible counting quotient measure on the kernel. -/
structure OpenImageKernelWeilData (μG : Measure G) (μD : Measure D) where
  kernelMeasure : Measure K
  kernelHaar : kernelMeasure.IsHaarMeasure
  kernelRightInvariant : kernelMeasure.IsMulRightInvariant
  quotientMeasure : Measure (LeftQuotient K)
  quotientCompatible :
    letI := kernelRightInvariant
    IsCompatible K μG kernelMeasure quotientMeasure
  quotientMap_eq :
    quotientMeasure.map (leftQuotientDescendHom q K le_rfl) = μD.comap f.range.subtype
  rationalQuotientMeasure : Measure (LeftQuotient ΓK)
  rationalCompatible :
    IsCompatible ΓK kernelMeasure Measure.count rationalQuotientMeasure

variable {μG : Measure G} [μG.IsHaarMeasure]
  {μD : Measure D} [μD.IsHaarMeasure]
  [DiscreteTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  {νΓ : Measure (LeftQuotient Γ)}

/-- The kernel Weil data exist whenever the source has a compatible counting
quotient measure and the homomorphism has open image and is open onto it. -/
theorem nonempty_openImageKernelWeilData (hf : Continuous f) (hopen : IsOpenMap f)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ) :
    Nonempty (OpenImageKernelWeilData f Γ μG μD) := by
  have : μG.IsMulRightInvariant := hνΓ.isMulRightInvariant
  have hj : IsOpenEmbedding (f.range.subtype : f.range → D) :=
    isOpenEmbedding_rangeSubtype f hopen
  let : LocallyCompactSpace f.range := hj.locallyCompactSpace
  let : SecondCountableTopology f.range :=
    TopologicalSpace.Subtype.secondCountableTopology (f.range : Set D)
  let μJ := μD.comap f.range.subtype
  have : μJ.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μD hj
  have hq : Continuous q := hf.subtype_mk _
  obtain ⟨μK, hμK, hright, νK, hνK, hμJ⟩ :=
    exists_isCompatible_ker_map_eq q μG μJ hq (hopen.subtype_mk _)
      f.rangeRestrict_surjective
  let : LocallyCompactSpace K :=
    (isClosed_singleton.preimage hq : IsClosed (K : Set G)).locallyCompactSpace
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have : DiscreteTopology ΓK := by
    apply SetLike.isDiscrete_iff_discreteTopology.mp
    exact (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›).preimage
      continuous_subtype_val.continuousOn Subtype.val_injective
  obtain ⟨νΓK, hνΓK⟩ := compatibleMeasureExists_counting ΓK μK
  exact ⟨⟨μK, hμK, hright, νK, hνK, hμJ, νΓK, hνΓK⟩⟩

/-- Choose the kernel Weil data for the prescribed source and target Haar
measures. -/
def openImageKernelWeilData (hf : Continuous f) (hopen : IsOpenMap f)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ) : OpenImageKernelWeilData f Γ μG μD :=
  Classical.choice (nonempty_openImageKernelWeilData f Γ hf hopen hνΓ)

/-- The source counting covolume factors as the kernel counting covolume
times the target counting covolume with the chosen target Haar measure. -/
theorem OpenImageKernelWeilData.measure_univ
    (w : OpenImageKernelWeilData f Γ μG μD) (Δ : Subgroup D)
    [DiscreteTopology Δ] [MeasurableSpace Δ] [BorelSpace Δ]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    {νΔ : Measure (LeftQuotient Δ)}
    (hf : Continuous f) (hopen : IsOpenMap f)
    (hΓ : Γ.map f = Δ ⊓ f.range) (hcover : ∀ y : D, ∃ x : G, y * (f x)⁻¹ ∈ Δ)
    (hνΓ : IsCompatible Γ μG Measure.count νΓ) (hνΔ : IsCompatible Δ μD Measure.count νΔ) :
    νΓ Set.univ = w.rationalQuotientMeasure Set.univ * νΔ Set.univ := by
  have : μG.IsMulRightInvariant := hνΓ.isMulRightInvariant
  have := w.kernelHaar
  have := w.kernelRightInvariant
  exact IsCompatible.measure_univ_count_openImage_of_kernel f Γ Δ hf hopen hΓ hcover
    hνΓ hνΔ w.quotientCompatible w.rationalCompatible w.quotientMap_eq

end Kernel

end Langlands.QuotientIntegration

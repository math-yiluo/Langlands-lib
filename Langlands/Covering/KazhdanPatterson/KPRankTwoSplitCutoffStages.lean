import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Global.LeftCosetWeilMeasure

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration

variable {G : Type*} [Group G] (Γ Z : Subgroup G)

/-- The orbital function cut off on rational classes, both pulled back to
classes modulo the rational stabilizer. -/
def cutoffOrbit (C : Set (LeftQuotient Γ)) (f : LeftQuotient Z → ℂ) :
    LeftQuotient (Γ ⊓ Z) → ℂ :=
  descend (Γ ⊓ Z) (fun g => C.indicator (fun _ => f (leftQuotientMap Z g)) (leftQuotientMap Γ g))
    (fun l g => by
      have hΓ := LeftCosetSpace.mk_subgroup_mul Γ ⟨l.val,l.property.1⟩ g
      have hZ := LeftCosetSpace.mk_subgroup_mul Z ⟨l.val,l.property.2⟩ g
      change leftQuotientMap Γ (l.val * g) = leftQuotientMap Γ g at hΓ
      change leftQuotientMap Z (l.val * g) = leftQuotientMap Z g at hZ
      rw [hΓ,hZ])

theorem cutoffOrbit_mk (C : Set (LeftQuotient Γ)) (f : LeftQuotient Z → ℂ) (g : G) :
    cutoffOrbit Γ Z C f (leftQuotientMap (Γ ⊓ Z) g) =
      C.indicator (fun _ => f (leftQuotientMap Z g)) (leftQuotientMap Γ g) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private theorem integral_count_subgroup_in_stages {L H : Subgroup G} {D : Subgroup H}
    (hL : IsDiscrete (L : Set G)) (hH : IsClosed (H : Set G)) (hle : L ≤ H)
    (hD : D = L.subgroupOf H)
    [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient D)] [BorelSpace (LeftQuotient D)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
    {νL : Measure (LeftQuotient L)} {νH : Measure (LeftQuotient H)}
    {νD : Measure (LeftQuotient D)}
    (hνL : IsCompatible L μG Measure.count νL) (hνH : IsCompatible H μG μH νH)
    (hνD : IsCompatible D μH Measure.count νD)
    {F : LeftQuotient L → ℂ} (hF : StronglyMeasurable F) (hiF : Integrable F νL)
    (A : LeftQuotient H → ℂ) (B : G → LeftQuotient D → ℂ)
    (hB : ∀ (g : G) (x : H), B g (leftQuotientMap D x) = F (leftQuotientMap L (x.val * g)))
    (hA : ∀ g, A (leftQuotientMap H g) = ∫ q, B g q ∂νD) :
    ∫ p, F p ∂νL = ∫ q, A q ∂νH := by
  subst D
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have := hνH.regular
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count L hL
  have : (Measure.count : Measure L).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  have hd : IsDiscrete (L.subgroupOf H : Set H) :=
    hL.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  have := LeftCosetSpace.isFiniteMeasureOnCompacts_count _ hd
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle
  have he : Measure.map e Measure.count = Measure.count := by
    ext S hS
    rw [Measure.map_apply (show Measurable e from e.continuous.measurable) hS,
      Measure.count_apply (hS.preimage (show Measurable e from e.continuous.measurable)), Measure.count_apply hS,
      ← e.injective.encard_image, image_preimage_eq _ e.surjective]
  refine hνL.integral_in_stages (L.isClosed_of_isDiscrete hL) hH hle he hνH hνD F hF hiF A ?_
  intro g
  rw [hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact hB g x

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient (Γ ⊓ Z))] [BorelSpace (LeftQuotient (Γ ⊓ Z))]

theorem measurable_cutoffOrbit (hΓ : IsDiscrete (Γ : Set G))
    {C : Set (LeftQuotient Γ)} (hC : MeasurableSet C) {f : LeftQuotient Z → ℂ}
    (hf : Measurable f) : Measurable (cutoffOrbit Γ Z C f) := by
  have hc := (Γ ⊓ Z : Subgroup G).isClosed_of_isDiscrete (hΓ.mono inf_le_left)
  apply (measurable_quotient_iff _ hc _).mpr
  have h := (hf.comp (LeftCosetSpace.continuous_mk Z).measurable).indicator
    (hC.preimage (LeftCosetSpace.continuous_mk Γ).measurable)
  exact h

/-- A fibre integral on any set of representatives covering the support suffices.
The intermediate quotient can have infinite total mass. -/
theorem integral_cutoffOrbit (hΓ : IsDiscrete (Γ : Set G)) (hZ : IsClosed (Z : Set G))
    [MeasurableSpace (LeftQuotient (Γ.subgroupOf Z))]
    [BorelSpace (LeftQuotient (Γ.subgroupOf Z))]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ]
    {νL : Measure (LeftQuotient (Γ ⊓ Z))} {νZ : Measure (LeftQuotient Z)}
    {νQ : Measure (LeftQuotient (Γ.subgroupOf Z))}
    (hνL : IsCompatible (Γ ⊓ Z) μG Measure.count νL) (hνZ : IsCompatible Z μG μZ νZ)
    (hνQ : IsCompatible (Γ.subgroupOf Z) μZ Measure.count νQ)
    {C : Set (LeftQuotient Γ)} (hC : MeasurableSet C) {f : LeftQuotient Z → ℂ}
    (hf : Measurable f) (hi : Integrable (cutoffOrbit Γ Z C f) νL)
    {S : Set G} (hS : Function.support f ⊆ leftQuotientMap Z '' S)
    (w : LeftQuotient Z → ℂ)
    (hw : ∀ g ∈ S, ∀ c : ℂ,
      (∫ q, C.indicator (fun _ => c) (relativeLeftQuotientMap Γ Z g q) ∂νQ) =
        w (leftQuotientMap Z g) * c) :
    (∫ p, cutoffOrbit Γ Z C f p ∂νL) = ∫ q, w q * f q ∂νZ := by
  have hd : Γ.subgroupOf Z = (Γ ⊓ Z : Subgroup G).subgroupOf Z := by
    ext x
    exact ⟨fun h => ⟨h,x.property⟩, fun h => h.1⟩
  refine integral_count_subgroup_in_stages (hΓ.mono inf_le_left) hZ inf_le_right hd hνL hνZ hνQ
    (measurable_cutoffOrbit Γ Z hΓ hC hf).stronglyMeasurable hi _
    (fun g q => C.indicator (fun _ => f (leftQuotientMap Z g)) (relativeLeftQuotientMap Γ Z g q)) ?_ ?_
  · intro g x
    rw [relativeLeftQuotientMap_mk, cutoffOrbit_mk,
      show leftQuotientMap Z (x.val * g) = leftQuotientMap Z g from
        LeftCosetSpace.mk_subgroup_mul Z x g]
  intro g
  by_cases hfg : f (leftQuotientMap Z g) = 0
  · rw [hfg, mul_zero]
    simp [Set.indicator]
  obtain ⟨y,hy,hey⟩ := hS hfg
  have hx : g * y⁻¹ ∈ Z := (LeftCosetSpace.mk_eq_mk_iff Z y g).mp hey
  let x : Z := ⟨g * y⁻¹,hx⟩
  have ht : relativeLeftQuotientMap Γ Z g =
      relativeLeftQuotientMap Γ Z y ∘ rightTranslate (Γ.subgroupOf Z) x := by
    funext q
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    change leftQuotientMap Γ (a.val * g) = leftQuotientMap Γ ((a.val * (g * y⁻¹)) * y)
    rw [mul_assoc, inv_mul_cancel_right]
  rw [← hey, ht]
  have hm := (hνQ.right_invariant x).integral_comp
    (rightTranslate (Γ.subgroupOf Z) x).toMeasurableEquiv.measurableEmbedding
    (fun q => C.indicator (fun _ => f (leftQuotientMap Z y)) (relativeLeftQuotientMap Γ Z y q))
  exact ((hm.trans (hw y hy _))).symm

end Langlands.KazhdanPatterson.RankTwoMoments

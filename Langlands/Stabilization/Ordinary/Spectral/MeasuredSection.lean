import Langlands.Global.OrbitSection
import Langlands.Analysis.Local.OpenHomWeilNormalization
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! Sections giving left translates of a closed normal subgroup in Haar integration. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.Global.WeilSiegel
open scoped ENNReal

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) (dh : Measure H)

/-- The base labels are left cosets of the inverses of the representatives. -/
structure MeasuredSection (H : Subgroup G) [MeasurableSpace (LeftQuotient H)]
    (dg : Measure G) (dh : Measure H) where
  sectionAt : LeftQuotient H → G
  measurable : Measurable sectionAt
  projects : ∀ x, leftQuotientMap H (sectionAt x)⁻¹ = x
  base : Measure (LeftQuotient H)
  [finite : SigmaFinite base]
  preserving : MeasurePreserving (fun p : LeftQuotient H × H => sectionAt p.1 * p.2.val)
    (base.prod dh) dg

namespace MeasuredSection

variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [dh.IsHaarMeasure]

private theorem from_compatible (hc : IsClosed (H : Set G)) [dh.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} (hν : IsCompatible H dg dh ν)
    {s : LeftQuotient H → G} (hs : Measurable s) (hr : ∀ x, leftQuotientMap H (s x) = x) :
    MeasurePreserving (fun p : LeftQuotient H × H => (s p.1)⁻¹ * p.2.val) (ν.prod dh) dg := by
  have : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have := Langlands.isInvInvariant_of_isMulRightInvariant dg
  have := Langlands.isInvInvariant_of_isMulRightInvariant dh
  let p := fun t : LeftQuotient H × H => (s t.1)⁻¹ * t.2.val
  have hm : Measurable p := (hs.comp measurable_fst).inv.mul (measurable_subtype_coe.comp measurable_snd)
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm, lintegral_prod (fun z => f (p z)) (hf.comp hm).aemeasurable]
  refine Eq.trans ?_ (lintegral_inv_eq_self (μ := dg) f)
  rw [hν.lintegral_eq_lintegral_quotientAverageENNReal hc (fun g => f g⁻¹) (hf.comp measurable_inv)]
  apply lintegral_congr
  intro x
  conv_rhs => rw [← hr x]
  change (∫⁻ y : H, f ((s x)⁻¹ * y.val) ∂dh) = ∫⁻ y : H, f (y.val * s x)⁻¹ ∂dh
  simpa only [mul_inv_rev, Subgroup.coe_inv] using
    (lintegral_inv_eq_self (μ := dh) (fun y : H => f ((s x)⁻¹ * y.val))).symm

/-- Both Haar normalizations may be fixed before choosing the base measure. -/
theorem exists_of_normal [H.Normal] (hc : IsClosed (H : Set G)) :
    Nonempty (MeasuredSection H dg dh) := by
  have : LocallyCompactSpace H := hc.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have := isMulRightInvariant_closedNormalSubgroup H hc dg dh
  have := leftQuotient_t2Space H hc
  have := leftQuotient_locallyCompactSpace H
  have := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  obtain ⟨ν,hν⟩ := compatibleMeasureExists H hc dg dh
  have := hν.regular
  obtain ⟨s,hs,h⟩ := exists_measurable_orbit_section (leftQuotientMap H)
    (leftQuotient_isOpenQuotientMap H).continuous
  have hr (x) := h x ((leftQuotient_isOpenQuotientMap H).surjective x)
  exact ⟨{ sectionAt := fun x => (s x)⁻¹
           measurable := hs.inv
           projects := fun x => by rw [inv_inv, hr]
           base := ν
           preserving := from_compatible H dg dh hc hν hs hr }⟩

end MeasuredSection
end Langlands.Stabilization.Ordinary.Spectral

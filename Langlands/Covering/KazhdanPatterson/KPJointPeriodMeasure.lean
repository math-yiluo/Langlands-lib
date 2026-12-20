import Langlands.Covering.KazhdanPatterson.KPJointPeriodProjection

/-! # Quotient measures and projected periods -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported
namespace Langlands.KazhdanPatterson
open _root_.Topology
variable {G H : Type*} [Group G] [Group H] (p : G →* H) (Γ : Subgroup G) (Δ : Subgroup H)
    (hm : Γ.map p = Δ) (hs : Function.Surjective p)
    [MeasurableSpace (LeftQuotient Γ)] [MeasurableSpace (LeftQuotient Δ)]
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "π" => kpPeriodProjection p Γ Δ hm

/-- Integrate the lifted diagonal on a measurable window of the base quotient. -/
def kpProjectedPeriod (h : Γ.map p = Δ) (s : Function.Surjective p)
    (ν : Measure Y) (f : G → ℂ) (B : Set Y) : ℂ :=
  ∫ q in B, kpProjectedDiagonal p Γ Δ h s f q ∂ν

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
    [BorelSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Δ)]
    {ν : Measure (LeftQuotient Γ)} {ρ : Measure (LeftQuotient Δ)}

section Pushforward
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Γ] [BorelSpace Γ] [MeasurableSpace Δ] [BorelSpace Δ]
    [LocallyCompactSpace H] [SecondCountableTopology H] [DiscreteTopology Δ]
    {μ : Measure G} {κ : Measure H}

include hm in
/-- With the counting normalization, a proper map transporting ambient measures
and identifying the two subgroups transports the compatible quotient measures. -/
theorem kpPeriodProjection.measurePreserving (hi : Set.InjOn p Γ) (hp : IsProperMap p)
    (hΔ : IsClosed (Δ : Set H)) (hμ : μ.map p = κ)
    (hν : IsCompatible Γ μ Measure.count ν) (hρ : IsCompatible Δ κ Measure.count ρ) :
    MeasurePreserving π ν ρ := by
  have hle : Γ ≤ Δ.comap p := Subgroup.map_le_iff_le_comap.mp hm.le
  let e := kpTraceSubgroupProjection p Γ Δ hle
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      exact Subtype.ext (hi a.property b.property (congrArg Subtype.val hab))
    · intro b
      have hb : b.val ∈ Γ.map p := hm.symm ▸ b.property
      obtain ⟨a,ha,he⟩ := hb
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  have hcount : Measure.map e (Measure.count : Measure Γ) = Measure.count := by
    have hc : Continuous e := (hp.continuous.comp continuous_subtype_val).subtype_mk _
    ext S hS
    rw [Measure.map_apply hc.measurable hS, Measure.count_apply (hc.measurable hS),
      Measure.count_apply hS, Set.encard_preimage_of_bijective he]
  have := leftQuotient_t2Space Δ hΔ
  have := leftQuotient_locallyCompactSpace Δ
  have := (leftQuotient_isOpenQuotientMap Δ).secondCountableTopology
  have := hν.regular
  have := hρ.regular
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have : (Measure.count : Measure Δ).IsOpenPosMeasure := ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hπ := kpPeriodProjection.proper p Γ Δ hm hp hΔ
  have hmπ := hπ.continuous.measurable
  have : IsFiniteMeasureOnCompacts (ν.map π) := by
    constructor
    intro B hB
    rw [Measure.map_apply hmπ hB.measurableSet]
    exact (hπ.isCompact_preimage hB).measure_lt_top
  refine ⟨hmπ, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hc : Continuous (φ : Y → ℝ) := φ.continuous
  rw [integral_map hmπ.aemeasurable hc.aestronglyMeasurable]
  exact kpTrace_quotient_integral p Γ Δ hle hp hΔ hμ hcount hν hρ φ (fun q => φ (π q)) (fun _ => rfl)
end Pushforward

omit [BorelSpace (LeftQuotient Γ)] in
include hm hs in
/-- A projected period equals the covering kernel integral over the entire inverse image. -/
theorem kpProjectedPeriod.eq_preimage [T2Space G] [LocallyCompactSpace G] [DiscreteTopology Γ]
    (hz : p.ker ≤ Subgroup.center G) (hp : IsOpenQuotientMap p)
    (hπ : MeasurePreserving π ν ρ) (f : C_c(G, ℂ)) {B : Set Y} (hB : MeasurableSet B) :
    kpProjectedPeriod p Γ Δ hm hs ρ f B =
      ∫ q in (π) ⁻¹' B, twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f q ∂ν := by
  have hc := kpProjectedDiagonal.continuous p Γ Δ hm hs hz hp f
  rw [kpProjectedPeriod, ← hπ.map_eq, setIntegral_map hB hc.aestronglyMeasurable hπ.measurable.aemeasurable]
  simp only [kpProjectedDiagonal.apply p Γ Δ hm hs hz]

end Langlands.KazhdanPatterson

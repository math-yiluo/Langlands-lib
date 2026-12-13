import Langlands.BaseChange.Unitary.SimilitudeChartProductOrbits
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalMeasures
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrabilityProof
import Langlands.BaseChange.Unitary.SimilitudeHaarUnimodularProof
import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription
import Langlands.BaseChange.Unitary.SimilitudeCyclicBorelAction

/-! # Quotient measure comparison for regular similitude charts -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2500000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory ValuativeRel

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- The two relative fibres admit compatible measures integrating every test orbit. -/
theorem UnramifiedSimilitudeDatum.integrableOrbitalMeasures
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
    {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    (∀ x, D.base.IsStablyConjugate γ x → HasIntegrableOrbitalMeasure (MonoidHom.id D.base.G) x) ∧
    ∀ δ, D.IsNormOf γ δ → HasIntegrableOrbitalMeasure D.action.toMonoidHom δ := by
  have : LocallyCompactSpace (D.base.centralizer γ) := (D.base.isClosed_centralizer γ).locallyCompactSpace
  obtain ⟨o, p, -, -⟩ := D.exists_regularOrbitalMeasures hγ Measure.haar
    (fun x => ⟨x.property.2.choose, x.property.2.choose_spec⟩)
    (fun δ => ⟨δ.property.2.choose, δ.property.2.choose_spec⟩)
  obtain ⟨hr, hr'⟩ := unramifiedSimilitudeHaarUnimodular D
  obtain ⟨hi, hi'⟩ := unramifiedSimilitudeRegularOrbitalIntegrability D
  constructor
  · intro x hx
    have hreg : D.base.IsRegularSemisimple x := by
      rw [SimilitudeModel.IsRegularSemisimple, ← hx.2.choose_spec]
      exact D.base.unitary.isRegularSemisimple_conj hγ _
    let t : {x | D.base.IsStablyConjugate γ x} := ⟨x, hx⟩
    refine ⟨D.base.normalizedHaar, o.centralizer t, ?_, hr, o.haar t, o.rightInvariant t,
      o.quotient t, o.compatible t, fun f => hi x hreg f _ (o.haar t) (o.rightInvariant t) _
        (o.compatible t)⟩
    unfold SimilitudeModel.normalizedHaar
    infer_instance
  · intro δ hδ
    have hreg : D.upper.IsRegularSemisimple (D.norm δ) := by
      rw [SimilitudeModel.IsRegularSemisimple, ← hδ.2.choose_spec]
      exact D.upper.unitary.isRegularSemisimple_conj (D.regular_baseChange hγ) _
    let t : {δ | D.IsNormOf γ δ} := ⟨δ, hδ⟩
    refine ⟨D.upper.normalizedHaar, p.centralizer t, ?_, hr', p.haar t, p.rightInvariant t,
      p.quotient t, p.compatible t, fun f => hi' δ hreg f _ (p.haar t) (p.rightInvariant t) _
        (p.compatible t)⟩
    unfold SimilitudeModel.normalizedHaar
    infer_instance

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [NeZero n] in
theorem continuous_ν₀ : Continuous D.ν₀ :=
  continuous_pi fun i => (D.relative i).base.continuous_multiplier.comp (continuous_apply i)

omit [NeZero n] in
theorem continuous_νₑ : Continuous D.νₑ :=
  continuous_pi fun i => (D.relative i).upper.continuous_multiplier.comp (continuous_apply i)

/-- Closedness of the ordinary chart, detected on the compact open level. -/
theorem isClosed_J₀ [Finite I] [Nonempty I] (c : ChartMultiplierConstraint) :
    IsClosed (D.J₀ c : Set D.P₀) := by
  cases c with
  | one =>
    change IsClosed (D.ν₀ ⁻¹' ((⊥ : Subgroup D.A₀) : Set D.A₀))
    rw [Subgroup.coe_bot]
    exact isClosed_singleton.preimage D.continuous_ν₀
  | common =>
    refine isClosed_of_isClosed_inf_of_isOpen D.isOpen_K₀ ?_
    let i₀ : I := Classical.arbitrary I
    let m : D.P₀ → ∀ i, F i := fun g i => D.ν₀ g i
    have hm : Continuous m := continuous_pi fun i =>
      Units.continuous_val.comp ((continuous_apply i).comp D.continuous_ν₀)
    let φ : F₀ → ∀ i, F i := fun a i => algebraMap F₀ (F i) a
    have hφ : Continuous φ := continuous_pi fun i =>
      LocalFieldRingHom.continuous_ringHom (algebraMap F₀ (F i))
    have hZ : IsCompact (φ '' {a | valuation F₀ a ≤ 1}) :=
      (IsNonarchimedeanLocalField.isCompact_closedBall F₀ 1).image hφ
    have he : ((D.J₀ .common ⊓ D.K₀ : Subgroup D.P₀) : Set D.P₀) =
        (D.K₀ : Set D.P₀) ∩ m ⁻¹' (φ '' {a | valuation F₀ a ≤ 1}) := by
      ext g
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage]
      rw [and_comm]
      refine and_congr_right fun hU => ?_
      change D.ν₀ g ∈ D.scalars₀.range ↔ _
      constructor
      · rintro ⟨a, ha⟩
        have hord := (D.mem_map_ν₀_K₀_iff _).mp ⟨g, hU, rfl⟩ i₀
        rw [← ha] at hord
        have hv : valuation (F i₀) (algebraMap F₀ (F i₀) a) = 1 :=
          (ofInstances_ord_eq_zero_iff ((map_ne_zero _).mpr a.ne_zero)).mp hord
        refine ⟨a, LocalFieldRingHom.valuation_le_one_of_map (algebraMap F₀ (F i₀)) hv.le, ?_⟩
        unfold m
        rw [← ha]
        rfl
      · rintro ⟨a, -, ha⟩
        have ha0 : a ≠ 0 := by
          rintro rfl
          apply (D.ν₀ g i₀).ne_zero
          exact (congrFun ha i₀).symm.trans (map_zero (algebraMap F₀ (F i₀)))
        exact ⟨Units.mk0 a ha0, funext fun i => Units.ext (congrFun ha i)⟩
    rw [he]
    exact D.isCompact_K₀.isClosed.inter (hZ.isClosed.preimage hm)

/-- Use the product Borel structure for the coordinatewise integrability theorem. -/
private theorem borel_orbital {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [m : MeasurableSpace G] [BorelSpace G] {τ : G →* G} {x : G}
    (h : HasIntegrableOrbitalMeasure τ x) :
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    HasIntegrableOrbitalMeasure τ x := by
  have he : m = borel G := BorelSpace.measurable_eq
  subst m
  exact h

theorem hasChartOrbitalDisintegration₀ [Finite I] [Nonempty I] (c : ChartMultiplierConstraint)
    {γ x : D.J₀ c} (hγ : D.IsRegular γ.val) (hx : x ∈ D.ordinaryFibre c γ)
    (hc : ChartClassIndexing D.ν₀ (D.C₀ c) D.B₀ (MonoidHom.id D.P₀) x) :
    letI : MeasurableSpace D.P₀ := borel D.P₀
    letI : BorelSpace D.P₀ := ⟨rfl⟩
    HasChartOrbitalDisintegration D.ν₀ (D.C₀ c) D.K₀ (MonoidHom.id D.P₀) x := by
  let := Fintype.ofFinite I
  have (i : I) : SecondCountableTopology (D.relative i).base.G :=
    (D.relative i).base.secondCountableTopology_G
  have hi := borel_orbital (HasIntegrableOrbitalMeasure.pi (MonoidHom.id D.P₀)
    (fun i => MonoidHom.id (D.relative i).base.G) x.val (fun _ _ => rfl)
    (fun _ => continuous_id) fun i =>
      ((D.relative i).integrableOrbitalMeasures (hγ i)).1 _ (hx i))
  let : MeasurableSpace D.P₀ := borel D.P₀
  let : BorelSpace D.P₀ := ⟨rfl⟩
  refine hasChartOrbitalDisintegration_of_integrable hc D.continuous_ν₀ continuous_id
    (D.isClosed_J₀ c) (fun _ h => h) D.isOpen_K₀ D.isCompact_K₀ D.isOpen_map_ν₀_K₀
    (inf_le_right.trans ((D.K₀_map_le_twistedCentralizer x.val).trans le_sup_left)) ?_ hi
  intro _ _ _ g _
  exact Subgroup.mem_sup_left (show D.ν₀ g ∈ D.B₀ from ⟨g, rfl⟩)

theorem hasChartOrbitalDisintegrationₑ [Finite I] [Nonempty I] (c : ChartMultiplierConstraint)
    {γ : D.J₀ c} {δ : D.Jₑ c} (hγ : D.IsRegular γ.val) (hδ : δ ∈ D.normFibre c γ)
    (hc : ChartClassIndexing D.νₑ (D.Cₑ c) (D.Bₑσ c) D.action.toMonoidHom δ) :
    letI : MeasurableSpace D.Pₑ := borel D.Pₑ
    letI : BorelSpace D.Pₑ := ⟨rfl⟩
    HasChartOrbitalDisintegration D.νₑ (D.Cₑ c) D.Kₑ D.action.toMonoidHom δ := by
  let := Fintype.ofFinite I
  have (i : I) : SecondCountableTopology (D.relative i).upper.G :=
    (D.relative i).upper.secondCountableTopology_G
  have hτ : Continuous D.action.toMonoidHom :=
    continuous_pi fun i => (D.relative i).continuous_action.comp (continuous_apply i)
  have hi := borel_orbital (HasIntegrableOrbitalMeasure.pi D.action.toMonoidHom
    (fun i => (D.relative i).action.toMonoidHom) δ.val (fun _ _ => rfl)
    (fun i => (D.relative i).continuous_action) fun i =>
      ((D.relative i).integrableOrbitalMeasures (hγ i)).2 _ (hδ i))
  let : MeasurableSpace D.Pₑ := borel D.Pₑ
  let : BorelSpace D.Pₑ := ⟨rfl⟩
  refine hasChartOrbitalDisintegration_of_integrable hc D.continuous_νₑ hτ
    (D.isClosed_Jₑ c) ?_ D.isOpen_Kₑ D.isCompact_Kₑ D.isOpen_map_νₑ_Kₑ
    (D.Bₑσ_inf_map_Kₑ_le c hγ hδ) (D.νₑ_mem_of_twistedConj_ne_zero c δ) hi
  intro k hk i h
  exact ((D.relative i).action_mem_hyperspecial_iff _).mpr (hk i h)

end SimilitudeChartDatum

/-- The normalized quotient comparisons for regular ordinary and twisted chart fibres. -/
theorem chartQuotientMeasureComparison [Finite I] [Nonempty I] (c : ChartMultiplierConstraint) :
    ChartQuotientMeasureComparison D c := by
  have h := D.chartNormFibreComparison_of_classDescription c
    (fun i => unramifiedSimilitudeRegularClassDescription (D.relative i))
  refine ⟨D.Bₑσ_eq_sup c, D.Kₑ_map_inf_fixed_le, fun γ hγ => ?_⟩
  obtain ⟨-, -, ho, ht, -⟩ := h.2.2.2 γ hγ
  exact ⟨fun x hx => ⟨D.K₀_map_le_twistedCentralizer x.val,
    D.hasChartOrbitalDisintegration₀ c hγ hx (ho x hx)⟩,
    fun δ hδ => ⟨D.νₑ_mem_of_twistedConj_ne_zero c δ,
      D.hasChartOrbitalDisintegrationₑ c hγ hδ (ht δ hδ),
      D.chartAssociatedCentralizerMeasures c γ δ hγ hδ⟩⟩

end Langlands.BaseChange.Unitary

import Langlands.Covering.KazhdanPatterson.DegreeWindowWeil
import Langlands.Covering.KazhdanPatterson.DegreeWindowHaar
import Langlands.BaseChange.EllipticCentralOrbitalFubini
import Langlands.BaseChange.RegularTransferMeasures

/-! # From a conjugation average on the central quotient to a Weil orbital integral -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set BaseChange TraceFormula
open scoped ENNReal

variable {E : Type*} [Group E] (t : E)
local notation "C" => twistedCentralizer (MonoidHom.id E) t
local notation "Z" => Subgroup.center E
local notation "Q" => E ⧸ Z

/-- The coset `xZ` determines the left coset `C(t) x⁻¹` indexing `x t x⁻¹`. -/
def centralOrbitProjection : Q → LeftQuotient C :=
  Quotient.lift (fun x => leftQuotientMap C x⁻¹) (fun x y h => by
    apply Quotient.sound
    change QuotientGroup.rightRel C x⁻¹ y⁻¹
    rw [QuotientGroup.rightRel_apply, inv_inv, twistedCentralizer_id]
    have hxy : x⁻¹ * y ∈ Z := QuotientGroup.leftRel_apply.mp h
    apply Subgroup.center_le_centralizer
    simpa using (Subgroup.center E).inv_mem hxy)

theorem centralOrbitProjection_mk (x : E) :
    centralOrbitProjection t (QuotientGroup.mk x) = leftQuotientMap C x⁻¹ := rfl

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem continuous_centralOrbitProjection : Continuous (centralOrbitProjection t) :=
  Continuous.quotient_lift ((leftQuotient_isOpenQuotientMap C).continuous.comp continuous_inv) _

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (E ⧸ Subgroup.center E)]
  [BorelSpace (E ⧸ Subgroup.center E)]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id E) t)]
  [BorelSpace (twistedCentralizer (MonoidHom.id E) t)]
  [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id E) t))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id E) t))]
  (o : E →* Multiplicative ℤ) (ho : Continuous fun x => (o x).toAdd)
  {m : ℕ} (hm : 0 < m) {z : Subgroup.center E} (hz : (o z.val).toAdd = m)
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [(degreeWindowQuotientMeasure o m (Subgroup.center E) μ).IsInvInvariant]
  {η : Measure (twistedCentralizer (MonoidHom.id E) t)}
  [η.IsMulLeftInvariant] [η.IsMulRightInvariant] [IsFiniteMeasureOnCompacts η]
  {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) t))}

include ho hm hz in
/-- The pushforward has the exact factor given by the centralizer window mass. -/
theorem IsCompatible.map_centralOrbitProjection (hν : IsCompatible C μ η ν) :
    (degreeWindowQuotientMeasure o m Z μ).map (centralOrbitProjection t) =
      degreeWindowVolume o m C η • ν := by
  have hC : IsClosed (C : Set E) :=
    TraceFormula.isClosed_twistedCentralizer (MonoidHom.id E) continuous_id t
  have hZ : Z ≤ C := by rw [twistedCentralizer_id]; exact Subgroup.center_le_centralizer _
  have he : centralOrbitProjection t ∘ Inv.inv ∘ (QuotientGroup.mk : E → Q) =
      leftQuotientMap C := by
    funext x
    change leftQuotientMap C (x⁻¹)⁻¹ = _
    rw [inv_inv]
  have hp := (continuous_centralOrbitProjection t).measurable
  rw [← Measure.map_inv_eq_self (degreeWindowQuotientMeasure o m Z μ),
    degreeWindowQuotientMeasure, Measure.map_map measurable_inv QuotientGroup.continuous_mk.measurable,
    Measure.map_map hp (measurable_inv.comp QuotientGroup.continuous_mk.measurable), he]
  exact hν.map_restrict_degreeWindow o C η ho hm (z := ⟨z.val, hZ z.property⟩) hz hC

include ho hm hz in
/-- The conjugation average on `E/Z` equals the orbital integral times the volume
of the centralizer window. The formula uses the total Bochner integral. -/
theorem IsCompatible.integral_centralConj_degreeWindow (hν : IsCompatible C μ η ν)
    {f : E → ℂ} (hf : Measurable f) :
    ∫ q, f (centralConj t q) ∂degreeWindowQuotientMeasure o m Z μ =
      ((degreeWindowVolume o m C η).toReal : ℂ) * orbitalIntegral t ν f := by
  let p := twistedOrbitFunction (MonoidHom.id E) t f
  have hc : Continuous (twistedOrbitFunction (MonoidHom.id E) t (id : E → E)) := by
    apply (leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have hp : Measurable p := by
    have he : p = f ∘ twistedOrbitFunction (MonoidHom.id E) t (id : E → E) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [he]
    exact hf.comp hc.measurable
  have he : (fun q => f (centralConj t q)) = fun q => p (centralOrbitProjection t q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H x =>
    change f (x * t * x⁻¹) = f ((x⁻¹)⁻¹ * t * x⁻¹)
    rw [inv_inv]
  rw [he, ← integral_map (continuous_centralOrbitProjection t).measurable.aemeasurable
    hp.aestronglyMeasurable, hν.map_centralOrbitProjection t o ho hm hz,
    integral_smul_measure, Complex.real_smul]
  rfl

end Langlands.QuotientIntegration

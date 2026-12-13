import Langlands.BaseChange.Unitary.SimilitudeRegularFibreLocalConstancy

/-! # Specializing regular similitude orbital identities -/

open Filter Langlands.HarmonicAnalysis MeasureTheory Topology
open scoped ENNReal NNReal

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

namespace SimilitudeRegularFibreMeasures

variable {γ : D.base.G} {hγ : D.base.IsRegularSemisimple γ}
  {a : SimilitudeRegularFibreChoices D γ} (o : SimilitudeRegularFibreMeasures D γ hγ a)
  (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G)

/-- Integrability and equality of the two stable sums are independent of
the representatives, frames and reference Haar measure at a regular point. -/
theorem matching_iff_of_measures {b : SimilitudeRegularFibreChoices D γ}
    (o' : SimilitudeRegularFibreMeasures D γ hγ b) :
    (o.HasIntegrableOrbits f φ ↔ o'.HasIntegrableOrbits f φ) ∧
      (o.ordinarySum f = o.twistedSum φ ↔ o'.ordinarySum f = o'.twistedSum φ) := by
  let : LocallyCompactSpace (D.base.centralizer γ) := (D.base.isClosed_centralizer γ).locallyCompactSpace
  let : SecondCountableTopology (D.base.centralizer γ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let := a.referenceHaar
  let := b.referenceHaar
  let q := Measure.haarScalarFactor b.reference a.reference
  have hq : 0 < q := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hs : b.reference = (q : ℝ≥0∞) • a.reference :=
    Measure.isMulLeftInvariant_eq_smul b.reference a.reference
  obtain ⟨hi, hF, hL⟩ := ((similitudeRegularFibreNormalization D) γ hγ).2 a b o o' q hq hs f φ
  refine ⟨hi, ?_⟩
  rw [hF, hL]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨congrArg _, fun he => smul_right_injective ℂ (inv_ne_zero hq') he⟩

/-- Every chosen normalized regular fibre has termwise integrability for
Schwartz–Bruhat tests. -/
theorem hasIntegrableOrbits : o.HasIntegrableOrbits f φ := by
  have h := similitudeRegularFibreLocalConstancy D γ hγ a o f φ
  obtain ⟨_, b, o', ho', _, _⟩ := mem_of_mem_nhds h
  exact (o.matching_iff_of_measures f φ o').1.mpr ho'

/-- Regular parameters with matching sums for a choice of measures. -/
def matchingLocus : Set D.base.G :=
  {x | ∃ (hx : D.base.IsRegularSemisimple x) (b : SimilitudeRegularFibreChoices D x)
    (o' : SimilitudeRegularFibreMeasures D x hx b), o'.ordinarySum f = o'.twistedSum φ}

/-- A stable equality holding at regular parameters arbitrarily close to
the given regular point also holds at that point. -/
theorem matching_of_frequently
    (h : ∃ᶠ x in 𝓝 γ, x ∈ matchingLocus (D := D) f φ) :
    o.HasIntegrableOrbits f φ ∧ o.ordinarySum f = o.twistedSum φ := by
  have hLoc := similitudeRegularFibreLocalConstancy D γ hγ a o f φ
  obtain ⟨x, ⟨hx, b, o', h'⟩, ⟨_, c, o'', _, hF, hL⟩⟩ := (h.and_eventually hLoc).exists
  have h'' := (o'.matching_iff_of_measures f φ o'').2.mp h'
  exact ⟨o.hasIntegrableOrbits f φ, hF.symm.trans (h''.trans hL)⟩

end SimilitudeRegularFibreMeasures

end

end Langlands.BaseChange.Unitary

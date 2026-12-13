import Langlands.BaseChange.Unitary.SimilitudeChartStableNormalization
import Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction
import Batteries.Tactic.OpenPrivate

/-! # Transport of stable chart sums from a common reference measure -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory MeasureTheory.Measure Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Shimura.KottwitzLocal Langlands.BaseChange.Unitary
open scoped NNReal ENNReal

namespace Langlands.Shimura.UnitaryFundamentalLemma

open private mapRepresentatives mapOrbitalMeasures mapOrbitalMeasures_centralizer
  integrable_and_orbitalIntegral_transport from Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P] [IsTopologicalGroup P]
  [MeasurableSpace P] [BorelSpace P] [T2Space P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [TopologicalSpace A] [IsTopologicalGroup A]
  {ν : P →* A} {C : Subgroup A} {K : Subgroup P} {τ : P →* P}
  {x : P} {μ : Measure P} {η : Measure (twistedCentralizer τ x)}
  (M : ChartOrbitalDisintegration ν C K τ x μ η)
  {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [MeasurableSpace T]
  [BorelSpace T] {mT : Measure T}

/-- One scalar compares the reference Haar measure with the chart intersection measure. -/
theorem exists_intersection_scale (hτ : Continuous τ) (hJ : IsClosed (C.comap ν : Set P))
    (a : T ≃ₜ* (C.comap ν).subgroupOf (twistedCentralizer τ x)) (mT : Measure T)
    [mT.IsHaarMeasure] : ∃ d : ℝ≥0, d ≠ 0 ∧
      d • mT.map (fun t => (a t).val) = M.intersectionMeasure := by
  have : LocallyCompactSpace (twistedCentralizer τ x) :=
    (isClosed_twistedCentralizer _ hτ x).locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer τ x) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hc : IsClosed ((C.comap ν).subgroupOf (twistedCentralizer τ x) : Set (twistedCentralizer τ x)) :=
    hJ.preimage continuous_subtype_val
  have : LocallyCompactSpace ((C.comap ν).subgroupOf (twistedCentralizer τ x)) := hc.locallyCompactSpace
  have : SecondCountableTopology ((C.comap ν).subgroupOf (twistedCentralizer τ x)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have := M.intersectionHaar_isHaar
  have := a.isHaarMeasure_map mT
  refine ⟨_, (haarScalarFactor_pos_of_isHaarMeasure M.intersectionHaar (mT.map a)).ne', ?_⟩
  unfold ChartOrbitalDisintegration.intersectionMeasure
  conv_rhs => rw [isMulLeftInvariant_eq_smul M.intersectionHaar (mT.map a)]
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_map (f := a) measurable_subtype_coe a.continuous.measurable]
  rfl

variable {B Q : Type*} [Group Q] [CommGroup B] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [MeasurableSpace Q] [BorelSpace Q] [T2Space Q] [LocallyCompactSpace Q]
  [SecondCountableTopology Q] [TopologicalSpace B] [IsTopologicalGroup B]
  {ξ : Q →* B} {U : Subgroup B} {L : Subgroup Q} {ρ : Q →* Q}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {θ : G →* G} {Y : Set G} {m : Measure G}

local notation "J" => Subgroup.comap ξ U

/-- The chart isomorphism identifies an ordinary centralizer with the
intersection of its ambient centralizer and the multiplier subgroup. -/
def chartReferenceEquiv (j : G ≃ₜ* J) (z : G) :
    twistedCentralizer (MonoidHom.id G) z ≃ₜ*
      (J).subgroupOf (twistedCentralizer (MonoidHom.id Q) (j z).val) :=
  (twistedCentralizerEquiv j (MonoidHom.id G) (MonoidHom.id J) (fun _ => rfl) z).trans
    { toFun := fun t => ⟨⟨t.val.val, congrArg Subtype.val
        (show t.val⁻¹ * j z * t.val = j z from t.property)⟩, t.val.property⟩
      invFun := fun t => ⟨⟨t.val.val, t.property⟩, Subtype.ext t.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

omit [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] [IsTopologicalGroup T]
  [BorelSpace T] [Group T] [TopologicalSpace T] in
/-- A common scale at the reference centralizer determines the scale of the whole
stable sum, even when the given chart and the multiplier subgroup use different coordinates. -/
theorem stable_chart_transport {d : ℝ≥0} (hd : d ≠ 0) (a : T → twistedCentralizer τ x)
    (ha : Measurable a) (hs : d • mT.map a = M.intersectionMeasure)
    {b : Measure Q} [b.IsHaarMeasure] {X : Set Q} (r : ChartOrbitalFamily ρ b X)
    (e : ∀ y : X, twistedCentralizer τ x ≃ₜ* twistedCentralizer ρ y.val)
    (he : ∀ y, MeasurePreserving (e y) η (r.measures.centralizer y))
    (hK : IsOpen (K.map ν : Set A)) (hL : IsOpen (L.map ξ : Set B))
    (hmem : ∀ y t, ξ (e y t).val ∈ U ↔ ν t.val ∈ C)
    (hunit : ∀ y t, chartMultiplierProjection ξ U (e y t).val ∈ L.map (chartMultiplierProjection ξ U) ↔
      chartMultiplierProjection ν C t.val ∈ K.map (chartMultiplierProjection ν C))
    {σ : J →* J} (j : G ≃ₜ* J) (hj : ∀ z, j (θ z) = σ (j z))
    (hY : ∀ z, z ∈ Y ↔ (j z).val ∈ X)
    (s : ConjugacyRepresentatives θ Y) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (o : RegularOrbitalMeasures θ m Y)
    (hJ : IsClosed (J : Set Q)) (hσ : ∀ z : J, (σ z).val = ρ z.val)
    (hc : Continuous σ) (ht : Continuous ρ) (hm : m.map j (L.subgroupOf J).carrier = 1)
    (hb : b L.carrier = 1) (hX : ∀ y ∈ X, ∀ g : Q, twistedConj ρ g y ∈ X)
    (hr : ∀ i, (r.reps.rep i).val ∈ J)
    (hdis : ∀ y : J, y.val ∈ X → HasChartOrbitalDisintegration ξ U L ρ y)
    (hn : ∀ i g k, twistedConj ρ g (r.reps.rep i).val = (j (s.rep k).val).val →
      ∃ l : T → twistedCentralizer θ (s.rep k).val, Measurable l ∧
        o.centralizer (s.rep k) = mT.map l ∧
        ∀ t, (j (l t).val).val = g⁻¹ * (e (r.reps.rep i) (a t)).val * g)
    {f : SchwartzBruhat J} {F : SchwartzBruhat Q} (hf : IsChartSphericalExtension J L f F) :
    (∀ k, Integrable (twistedOrbitFunction θ (s.rep k).val (f ∘ j)) (o.quotient (s.rep k))) ∧
      s.signedOrbitalIntegral o (fun _ => 1) (f ∘ j) = d • r.stableLinear F := by
  let Z := {z : J | z.val ∈ X}
  have hz : ∀ z, z ∈ Y ↔ j z ∈ Z := hY
  let s' := mapRepresentatives j hj hz s
  let o' := mapOrbitalMeasures j hj hz o
  have : (m.map j).IsHaarMeasure := j.isHaarMeasure_map m
  have : (m.map j).IsMulRightInvariant := isMulRightInvariant_map j m
  have hv := r.stableLinear_eq_chart_smul s' o' hJ hσ hc ht hm hb (fun _ => Iff.rfl)
    hX hr hdis hd
  have hm' : ∀ i (N : ChartOrbitalDisintegration ξ U L ρ (r.reps.rep i).val b
      (r.measures.centralizer (r.reps.rep i))) g k,
      twistedConj ρ g (r.reps.rep i).val = (s'.rep k).val.val →
        d • (o'.centralizer (s'.rep k)).map (fun t => t.val.val) = N.intersectionConjugate g := by
    intro i N g k hg
    let y := r.reps.rep i
    obtain ⟨l,hl,ho,hl'⟩ := hn i g k hg
    let c := twistedCentralizerEquiv j θ σ hj (s.rep k).val
    have ho' : o'.centralizer (s'.rep k) = (o.centralizer (s.rep k)).map c :=
      mapOrbitalMeasures_centralizer j hj hz o (s.rep k)
    let v := fun t : twistedCentralizer ρ y.val => g⁻¹ * t.val * g
    have hvc : Measurable v := ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
    have ec : Measurable (e y) := (e y).continuous.measurable
    have cc : Measurable c := c.continuous.measurable
    have vv : Measurable (fun t : twistedCentralizer σ (s'.rep k).val => t.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    erw [ho', ho, Measure.map_map cc hl, Measure.map_map vv (cc.comp hl),
      N.intersectionConjugate_eq, ← M.map_intersectionMeasure N (e y) (he y) ht hJ hK hL
        (hmem y) (hunit y), ← hs, Measure.map_smul _ ec.aemeasurable, Measure.map_map ec ha,
      Measure.map_smul _ hvc.aemeasurable, Measure.map_map hvc (ec.comp ha)]
    exact congrArg (fun u : T → Q => d • mT.map u) (funext hl')
  obtain ⟨hint,hsum⟩ := hv hm' hf
  have htr k := integrable_and_orbitalIntegral_transport j hj hz o (s.rep k) f
  refine ⟨fun k => (htr k).1.mp (hint k), Eq.trans ?_ hsum⟩
  simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
  exact Finset.sum_congr rfl fun k _ => (htr k).2.symm

end Langlands.Shimura.UnitaryFundamentalLemma

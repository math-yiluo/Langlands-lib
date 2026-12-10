import Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitalIntegral
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.BaseChange.Unitary.RegularUnitFundamentalLemmaStatement
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Orbital integrals on corresponding regular unitary classes -/

noncomputable section

set_option autoImplicit false

open Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum

universe u v

local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : MeasurableSpace D.H := borel _
local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : BorelSpace D.H := ⟨rfl⟩

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

local notation "θG" => MonoidHom.id D.G
local notation "θH" => D.twist.toMonoidHom
local notation "fG" => Set.indicator (D.KG.subgroup : Set D.G) (fun _ => (1 : ℂ))
local notation "fH" => Set.indicator (D.KH.subgroup : Set D.H) (fun _ => (1 : ℂ))

private theorem regularHaar {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsHaarMeasure μ] : μ.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ

/-- Finiteness of the ordinary double cosets gives integrability for any compatible
quotient measure with ambient level of volume one. -/
theorem integrable_ordinaryUnit {X : Set D.G} (x : X) (hx : D.IsRegularSemisimple x.val.val)
    (μ : Measure D.G) [IsHaarMeasure μ] (hμ : μ (D.KG.subgroup : Set D.G) = 1)
    (o : RegularOrbitalMeasures θG μ X) :
    Integrable (twistedOrbitFunction θG x.val fG) (o.quotient x) := by
  let : LocallyCompactSpace D.H := D.locallyCompactSpace_H
  let : SecondCountableTopology D.H := D.secondCountableTopology_H
  let : LocallyCompactSpace D.G := D.isClosed_G.locallyCompactSpace
  let : SecondCountableTopology D.G := IsEmbedding.subtypeVal.secondCountableTopology
  have hC := isClosed_twistedCentralizer θG (continuous_id : Continuous (id : D.G → D.G)) x.val
  let : LocallyCompactSpace (D.centralizer x.val) := hC.locallyCompactSpace
  let : SecondCountableTopology (D.centralizer x.val) := IsEmbedding.subtypeVal.secondCountableTopology
  let := o.haar x
  let := o.rightInvariant x
  let : μ.Regular := regularHaar μ
  let : (o.centralizer x).Regular := regularHaar (o.centralizer x)
  exact (unitOrbitFormula_of_compatible θG x.val D.KG.openSubgroup (fun _ h => h)
    D.KG.isCompact hC μ (o.centralizer x) (o.quotient x) (o.compatible x) hμ).2.2
    (D.finite_regularUnitDoubleCosets x.val hx)

private theorem conj_agree_on_centralizer {A : Type*} [Group A] {a z p q : A}
    (hpq : p * a * p⁻¹ = q * a * q⁻¹) (hz : Commute z a)
    (hc : ∀ {s t : A}, Commute s a → Commute t a → Commute s t) :
    p * z * p⁻¹ = q * z * q⁻¹ := by
  have h : Commute (q⁻¹ * p) a := by
    show (q⁻¹ * p) * a = a * (q⁻¹ * p)
    calc
      _ = q⁻¹ * (p * a * p⁻¹) * p := by group
      _ = _ := by rw [hpq]; group
  calc
    _ = q * ((q⁻¹ * p) * z) * p⁻¹ := by group
    _ = _ := by rw [(hc h hz).eq]; group

variable [LinearOrder D.W]

local notation "L" => D.frobeniusLevel
local notation "t" => D.frobeniusTwist
local notation "θE" => MulEquiv.toMonoidHom (KottwitzLevel.theta L t)
local notation "eG" => D.frobeniusGEquiv
local notation "eH" => D.frobeniusHEquiv

private theorem centralizer_transport {γ x : D.G} {δ : D.H}
    (hγ : D.IsRegularSemisimple γ.val) {hG hH : D.H}
    (hx : MulAut.conj hG γ.val = x.val) (hδ : MulAut.conj hH γ.val = D.norm δ)
    {c : D.frobeniusModel.Ambient} (hc : (L).correspondsThrough t (eG x) (eH δ) c)
    (e : (L).ordinaryCentralizer (eG x) ≃ₜ* (L).centralizer t (eH δ))
    (he : ∀ z, ((e z : (L).GE) : D.frobeniusModel.Ambient) =
      c * ((z : (L).G) : D.frobeniusModel.Ambient) * c⁻¹) :
    e ∘ twistedCentralizerEquiv eG θG (MonoidHom.id (L).G) (fun _ => rfl) x ∘
        D.centralizerConj hγ hG hx =
    twistedCentralizerEquiv eH θH θE D.frobeniusHEquiv_twist δ ∘
        D.twistedCentralizerConj hγ hH hδ := by
  let E := D.frobeniusModel.embed
  have hn := ((kottwitzFixedPointCorrespondence L t).1 (eG x) (eH δ) c hc).1
  rw [D.frobeniusHEquiv_norm, D.frobeniusHEquiv_val, D.frobeniusGEquiv_val] at hn
  have hx' := congrArg E hx
  have hδ' := congrArg E hδ
  simp only [MulAut.conj_apply, map_mul, map_inv] at hx' hδ'
  have hpq : (c * E hG) * E γ.val * (c * E hG)⁻¹ = E hH * E γ.val * (E hH)⁻¹ := by
    calc
      _ = c * (E hG * E γ.val * (E hG)⁻¹) * c⁻¹ := by group
      _ = _ := by rw [hx', ← hn, hδ']
  funext z
  apply Subtype.ext
  apply Subtype.ext
  change ((e (twistedCentralizerEquiv eG θG (MonoidHom.id (L).G) (fun _ => rfl) x
    (D.centralizerConj hγ hG hx z)) : (L).GE) : D.frobeniusModel.Ambient) =
    E (MulAut.conj hH z.val.val)
  rw [he]
  change c * E (MulAut.conj hG z.val.val) * c⁻¹ = E (MulAut.conj hH z.val.val)
  simp only [MulAut.conj_apply, map_mul, map_inv]
  have hz : Commute z.val.val γ.val := by
    have h : z.val ∈ twistedCentralizer θG γ := z.property
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at h
    exact congrArg (fun y : D.G => y.val) h
  calc
    _ = (c * E hG) * E z.val.val * (c * E hG)⁻¹ := by group
    _ = _ := conj_agree_on_centralizer hpq (hz.map E)
      (D.frobeniusModel.commute_of_commute_regular (D.frobeniusModel_regular hγ))

private theorem indicator_comp {G H : Type*} (e : G → H) (K : Set G) (J : Set H)
    (he : ∀ x, e x ∈ J ↔ x ∈ K) :
    J.indicator (fun _ => (1 : ℂ)) ∘ e = K.indicator (fun _ => 1) := by
  funext x
  by_cases hx : x ∈ K
  · rw [Function.comp_apply, Set.indicator_of_mem ((he x).mpr hx), Set.indicator_of_mem hx]
  · rw [Function.comp_apply, Set.indicator_of_notMem (mt (he x).mp hx), Set.indicator_of_notMem hx]

set_option maxHeartbeats 1000000 in
/-- On a corresponding pair, the centralizer transport from the norm relation agrees
with the two transports of the common regular centralizer measure. -/
theorem compare_regularUnitOrbitalIntegrals {γ : D.G} {X : Set D.G} {Y : Set D.H}
    (hγ : D.IsRegularSemisimple γ.val) (x : X) (δ : Y)
    {c : D.frobeniusModel.Ambient} (hc : (L).correspondsThrough t (eG x.val) (eH δ.val) c)
    (μG : Measure D.G) (μH : Measure D.H) [IsHaarMeasure μG] [IsHaarMeasure μH]
    (hμG : μG (D.KG.subgroup : Set D.G) = 1) (hμH : μH (D.KH.subgroup : Set D.H) = 1)
    (oG : RegularOrbitalMeasures θG μG X) (oH : RegularOrbitalMeasures θH μH Y)
    (m : Measure (D.centralizer γ))
    {hG hH : D.H} (hx : MulAut.conj hG γ.val = x.val.val) (hδ : MulAut.conj hH γ.val = D.norm δ.val)
    (hmG : oG.centralizer x = Measure.map (D.centralizerConj hγ hG hx) m)
    (hmH : oH.centralizer δ = Measure.map (D.twistedCentralizerConj hγ hH hδ) m) :
    (Integrable (twistedOrbitFunction θG x.val fG) (oG.quotient x) ↔
      Integrable (twistedOrbitFunction θH δ.val fH) (oH.quotient δ)) ∧
    twistedOrbitalIntegral θG x.val (oG.quotient x) fG =
      twistedOrbitalIntegral θH δ.val (oH.quotient δ) fH := by
  let := D.locallyCompactSpace_frobeniusLevel_GE
  let := D.secondCountableTopology_frobeniusLevel_GE
  have ho := D.isOpen_frobeniusLevel_KE
  have hUnit := kottwitzUnitOrbitalIntegral_eq L t D.frobeniusModel.continuous_σ
    D.isCompact_frobeniusLevel_KE ho
  obtain ⟨e, he, hMatching⟩ := hUnit.2.2.2.2.2 (eG x.val) (eH δ.val) c hc
  let θG' := MonoidHom.id (L).G
  let : MeasurableSpace (L).G := KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace (L).GE := KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace (twistedCentralizer θG' (eG x.val)) := KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace (twistedCentralizer θE (eH δ.val)) := KottwitzBorel.subgroupMeasurableSpace _
  let : BorelSpace (L).G := ⟨rfl⟩
  let : BorelSpace (L).GE := ⟨rfl⟩
  let : BorelSpace (twistedCentralizer θG' (eG x.val)) := ⟨rfl⟩
  let : BorelSpace (twistedCentralizer θE (eH δ.val)) := ⟨rfl⟩
  have hG' (z : D.G) : eG (θG z) = θG' (eG z) := rfl
  let eCG : D.centralizer x.val ≃ₜ* twistedCentralizer θG' (eG x.val) :=
    twistedCentralizerEquiv eG θG θG' hG' x.val
  let eCH : twistedCentralizer θH δ.val ≃ₜ* twistedCentralizer θE (eH δ.val) :=
    twistedCentralizerEquiv eH θH θE D.frobeniusHEquiv_twist δ.val
  let μG' := Measure.map eG μG
  let μH' := Measure.map eH μH
  let mG' := Measure.map eCG (oG.centralizer x)
  let mH' := Measure.map eCH (oH.centralizer δ)
  let eQG := twistedOrbitQuotientEquiv eG θG θG' hG' x.val
  let eQH := twistedOrbitQuotientEquiv eH θH θE D.frobeniusHEquiv_twist δ.val
  let νG' := Measure.map eQG (oG.quotient x)
  let νH' := Measure.map eQH (oH.quotient δ)
  let : μG'.IsHaarMeasure := (eG).isHaarMeasure_map μG
  let : μH'.IsHaarMeasure := (eH).isHaarMeasure_map μH
  let := oG.haar x
  let := oG.rightInvariant x
  let := oH.rightInvariant δ
  let : mG'.IsHaarMeasure := eCG.isHaarMeasure_map (oG.centralizer x)
  let : mG'.IsMulRightInvariant := isMulRightInvariant_map eCG (oG.centralizer x)
  let : mH'.IsMulRightInvariant := isMulRightInvariant_map eCH (oH.centralizer δ)
  have hGCompat : IsCompatible (twistedCentralizer θG' (eG x.val)) μG' mG' νG' :=
    isCompatible_map_equiv eG _ _ eCG (fun _ => rfl) eQG (fun _ => rfl)
      μG (oG.centralizer x) (oG.quotient x) (oG.compatible x)
  have hHCompat : IsCompatible (twistedCentralizer θE (eH δ.val)) μH' mH' νH' :=
    isCompatible_map_equiv eH _ _ eCH (fun _ => rfl) eQH (fun _ => rfl)
      μH (oH.centralizer δ) (oH.quotient δ) (oH.compatible δ)
  have heCG : Measurable (eCG : D.centralizer x.val → twistedCentralizer θG' (eG x.val)) :=
    eCG.continuous.measurable
  have heCH : Measurable (eCH : twistedCentralizer θH δ.val → twistedCentralizer θE (eH δ.val)) :=
    eCH.continuous.measurable
  have he' : Measurable (e : twistedCentralizer θG' (eG x.val) →
      twistedCentralizer θE (eH δ.val)) := e.continuous.measurable
  have hm : Measure.map e mG' = mH' := by
    have hsG : Measurable (D.centralizerConj hγ hG hx : D.centralizer γ → D.centralizer x.val) :=
      (D.centralizerConj hγ hG hx).continuous.measurable
    have hsH : Measurable (D.twistedCentralizerConj hγ hH hδ :
        D.centralizer γ → twistedCentralizer θH δ.val) :=
      (D.twistedCentralizerConj hγ hH hδ).continuous.measurable
    calc
      _ = Measure.map ((e ∘ eCG) ∘ D.centralizerConj hγ hG hx) m := by
        dsimp only [mG']
        rw [hmG, Measure.map_map he' heCG, Measure.map_map (he'.comp heCG) hsG]
      _ = Measure.map (eCH ∘ D.twistedCentralizerConj hγ hH hδ) m :=
        congrArg (fun g => Measure.map g m) (D.centralizer_transport hγ hx hδ hc e he)
      _ = Measure.map eCH (Measure.map (D.twistedCentralizerConj hγ hH hδ) m) :=
        (Measure.map_map heCH hsH).symm
      _ = _ := congrArg (fun z => Measure.map eCH z) hmH.symm
  have hKG : μG' ((L).K : Set (L).G) = 1 := by
    have heG : Measurable (eG : D.G → (L).G) := (eG).continuous.measurable
    change Measure.map eG μG _ = _
    rw [Measure.map_apply heG hUnit.2.1.measurableSet,
      show eG ⁻¹' ((L).K : Set (L).G) = D.KG.subgroup from Set.ext D.frobeniusGEquiv_mem_level]
    exact hμG
  have hKH : μH' ((L).KE : Set (L).GE) = 1 := by
    have heH : Measurable (eH : D.H → (L).GE) := (eH).continuous.measurable
    change Measure.map eH μH _ = _
    rw [Measure.map_apply heH ho.measurableSet,
      show eH ⁻¹' ((L).KE : Set (L).GE) = D.KH.subgroup from Set.ext D.frobeniusHEquiv_mem_level]
    exact hμH
  let : (Measure.map e mG').IsMulRightInvariant := isMulRightInvariant_map e mG'
  have hHCompat' : IsCompatible (twistedCentralizer θE (eH δ.val)) μH' (Measure.map e mG') νH' := by
    convert hHCompat using 1
  have hMatch := hMatching μG' μH' mG' νG' νH' hGCompat hHCompat' hKG hKH
  have hOrd := integrable_and_twistedOrbitalIntegral_map_equiv eG θG θG' hG' x.val
    (oG.quotient x) (((L).K : Set (L).G).indicator (fun _ => 1))
  have hTw := integrable_and_twistedOrbitalIntegral_map_equiv eH θH θE D.frobeniusHEquiv_twist δ.val
    (oH.quotient δ) (((L).KE : Set (L).GE).indicator (fun _ => 1))
  rw [indicator_comp eG _ _ D.frobeniusGEquiv_mem_level] at hOrd
  rw [indicator_comp eH _ _ D.frobeniusHEquiv_mem_level] at hTw
  exact ⟨hOrd.1.symm.trans (hMatch.2.2.2.trans hTw.1),
    hOrd.2.symm.trans (hMatch.2.2.1.trans hTw.2)⟩

end Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum

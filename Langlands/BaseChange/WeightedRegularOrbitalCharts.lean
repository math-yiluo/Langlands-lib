import Langlands.BaseChange.RegularOrbitalProfilesFromCharts
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-! # Character weights in ordinary regular orbital charts -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {B : Type v} [TopologicalSpace B] {R : Set G} {p : R → B}
local notation "idG" => MonoidHom.id G

/-- The locally constant character on the left cosets of a subgroup in its kernel. -/
def quotientCharacter (T : Subgroup G) (ω : G →* Circle)
    (hω : ∀ t ∈ T, ω t = 1) : LeftQuotient T → ℂ :=
  descend T (fun x => (ω x : ℂ)) fun t x => by simp [hω t.val t.property]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem quotientCharacter_mk (T : Subgroup G) (ω : G →* Circle)
    (hω : ∀ t ∈ T, ω t = 1) (x : G) :
    quotientCharacter T ω hω (leftQuotientMap T x) = (ω x : ℂ) := rfl

/-- Local constancy descends along the open quotient map. -/
theorem locallyConstant_quotientCharacter (T : Subgroup G) (ω : G →* Circle)
    (hω : ∀ t ∈ T, ω t = 1) (hl : IsLocallyConstant fun x => (ω x : ℂ)) :
    IsLocallyConstant (quotientCharacter T ω hω) := by
  intro U
  rw [← (leftQuotient_isOpenQuotientMap T).isQuotientMap.isCoinducing.isOpen_preimage]
  exact hl U

namespace RegularOrbitalChart

variable (c : RegularOrbitalChart (MonoidHom.id G) p)

omit [IsTopologicalGroup G] in
/-- The section of the chart has its prescribed parameter. -/
theorem representative_parameter (t : c.parameters) : p (c.representative t) = t.val := by
  have he : (c.chart (t, leftQuotientMap c.centralizer 1)).val = c.representative t :=
    Subtype.ext (by simpa only [twistedConj_one] using c.apply_mk t 1)
  rw [← he]
  exact c.parameter _

omit [IsTopologicalGroup G] in
/-- The section representatives are continuous. -/
theorem continuous_representative : Continuous c.representative := by
  have he (t : c.parameters) : (c.chart (t, leftQuotientMap c.centralizer 1)).val =
      c.representative t := Subtype.ext (by simpa only [twistedConj_one] using c.apply_mk t 1)
  rw [← funext he]
  exact continuous_subtype_val.comp (c.chart.continuous.comp (continuous_id.prodMk continuous_const))

omit [IsTopologicalGroup G] in
/-- For a point in the chart, choose a conjugator representing its coset coordinate. -/
theorem exists_chart_mk (r : R) (hr : p r ∈ c.parameters) :
    ∃ x : G, c.chart (⟨p r, hr⟩, leftQuotientMap c.centralizer x) = ⟨r, hr⟩ := by
  let z := c.chart.symm ⟨r, hr⟩
  have hz : c.chart z = ⟨r, hr⟩ := c.chart.apply_symm_apply _
  have ht : z.1 = (⟨p r, hr⟩ : c.parameters) := Subtype.ext (by rw [← c.parameter z, hz])
  obtain ⟨x, hx⟩ := Quotient.exists_rep z.2
  exact ⟨x, (congrArg c.chart (Prod.ext ht.symm hx)).trans hz⟩

variable (ω : G →* Circle) (hω : ∀ t ∈ c.centralizer, ω t = 1)

/-- The character of the conjugating coordinate of an ordinary orbital chart. -/
def conjugatorCharacter : (p ⁻¹' c.parameters : Set R) → ℂ :=
  fun r => quotientCharacter c.centralizer ω hω (c.chart.symm r).2

theorem locallyConstant_conjugatorCharacter (hl : IsLocallyConstant fun x => (ω x : ℂ)) :
    IsLocallyConstant (c.conjugatorCharacter ω hω) :=
  (locallyConstant_quotientCharacter c.centralizer ω hω hl).comp_continuous
    (continuous_snd.comp c.chart.symm.continuous)

omit [IsTopologicalGroup G] in
@[simp]
theorem conjugatorCharacter_chart_mk (t : c.parameters) (x : G) :
    c.conjugatorCharacter ω hω (c.chart (t, leftQuotientMap c.centralizer x)) = (ω x : ℂ) := by
  rw [conjugatorCharacter, c.chart.symm_apply_apply]
  rfl

variable [T2Space G]

/-- On a clopen parameter patch, multiply the test by a function of its conjugator
character and extend by zero. The test originally has support in the chart's regular locus. -/
def modifyTest (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters) (a : ℂ → ℂ)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R) : SchwartzBruhat G := by
  let S : Set R := p ⁻¹' K
  have hfc : IsCompact (Subtype.val ⁻¹' Function.support f : Set R) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hf)).mpr
      (Hecke.TestFunction.isCompact_support f)
  let fR : SchwartzBruhat R :=
    ⟨(f : G → ℂ) ∘ Subtype.val, f.locallyConstant.comp_continuous continuous_subtype_val,
      HasCompactSupport.of_support_subset_isCompact hfc subset_rfl⟩
  let fS := SchwartzBruhat.restrictClosed (hK.1.preimage hp) fR
  let w : S → ℂ := fun s => a (c.conjugatorCharacter ω hω (inclusion (preimage_mono hKV) s))
  have hw : IsLocallyConstant w :=
    ((c.locallyConstant_conjugatorCharacter ω hω hl).comp a).comp_continuous
      (continuous_inclusion (preimage_mono hKV))
  let f' : SchwartzBruhat S :=
    ⟨w * (fS : S → ℂ), hw.mul fS.locallyConstant, fS.hasCompactSupport.mul_left⟩
  exact SchwartzBruhat.extendZero hR (SchwartzBruhat.extendZero (hK.2.preimage hp) f')

theorem modifyTest_apply_of_mem (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters) (a : ℂ → ℂ)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R)
    (r : R) (hr : p r ∈ K) :
    c.modifyTest ω hω hR hp hl hK hKV a f hf r.val =
      a (c.conjugatorCharacter ω hω ⟨r, hKV hr⟩) * f r.val := by
  rw [modifyTest, SchwartzBruhat.extendZero_apply_subtype,
    SchwartzBruhat.extendZero_apply_of_mem (U := p ⁻¹' K) (x := r) _ _ hr]
  rfl

theorem modifyTest_apply_of_not_mem (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters) (a : ℂ → ℂ)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R)
    (r : R) (hr : p r ∉ K) :
    c.modifyTest ω hω hR hp hl hK hKV a f hf r.val = 0 := by
  simp only [modifyTest, SchwartzBruhat.extendZero_apply_subtype,
    SchwartzBruhat.extendZero_apply_of_not_mem (U := p ⁻¹' K) (x := r) _ _ hr]

theorem support_modifyTest (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters) (a : ℂ → ℂ)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R) :
    Function.support (c.modifyTest ω hω hR hp hl hK hKV a f hf) ⊆ R := by
  intro x hx
  by_contra hn
  exact hx (SchwartzBruhat.extendZero_apply_of_not_mem _ _ hn)

omit [IsTopologicalGroup G] [T2Space G] in
include hω in
/-- The chart's stabilizer condition gives character triviality at its section. -/
theorem weight_trivial_representative (t : c.parameters) :
    ∀ x ∈ twistedCentralizer idG (c.representative t : G), ω x = 1 := by
  rw [c.stabilizer t]
  exact hω

omit [T2Space G] in
/-- Character triviality at one point of the chart gives triviality on the fixed
centralizer of the chart. -/
theorem weight_trivial_of_chartPoint (r : R) (hr : p r ∈ c.parameters)
    (h : ∀ t ∈ twistedCentralizer idG r.val, ω t = 1) :
    ∀ t ∈ c.centralizer, ω t = 1 := by
  let z : c.parameters := ⟨p r, hr⟩
  obtain ⟨x, hx⟩ := c.exists_chart_mk r hr
  have hr' : r.val = twistedConj idG x (c.representative z : G) := by
    rw [← c.apply_mk z x, hx]
  intro t ht
  have ht' : t ∈ twistedCentralizer idG (c.representative z : G) := c.stabilizer z ▸ ht
  let t' := twistedCentralizerConj idG (c.representative z : G) x ⟨t, ht'⟩
  have hm : t'.val ∈ twistedCentralizer idG r.val := hr'.symm ▸ t'.property
  have htval : t'.val = x⁻¹ * t * x := twistedCentralizerConj_apply_coe _ _ _ _
  calc
    ω t = ω t'.val := by
      rw [htval, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    _ = 1 := h _ hm

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
variable {M : RegularOrbitalMeasures (MonoidHom.id G) μ R}

/-- At the section, the weighted integral is the ordinary integral of the test
multiplied by the chart character. -/
theorem weightedOrbitalIntegral_representative (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R)
    (t : c.parameters) (ht : t.val ∈ K) :
    weightedOrbitalIntegral ω (c.representative t : G) (c.weight_trivial_representative ω hω t)
      (M.quotient (c.representative t)) f =
    twistedOrbitalIntegral idG (c.representative t : G) (M.quotient (c.representative t))
      (c.modifyTest ω hω hR hp hl hK hKV id f hf) := by
  unfold weightedOrbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    let y := c.chart (t, leftQuotientMap c.centralizer x)
    have hy : p y.val ∈ K := (c.parameter _).symm ▸ ht
    have hy' : y.val.val = x⁻¹ * (c.representative t : G) * x := c.apply_mk t x
    rw [weightedOrbitFunction_mk]
    change _ = (c.modifyTest ω hω hR hp hl hK hKV id f hf) (x⁻¹ * (c.representative t : G) * x)
    rw [← hy', c.modifyTest_apply_of_mem ω hω hR hp hl hK hKV id f hf y.val hy]
    change _ = id (c.conjugatorCharacter ω hω y) * f y.val.val
    simp only [y, id_eq, c.conjugatorCharacter_chart_mk]

/-- Multiplication by the inverse chart character realizes an ordinary section integral
as a weighted one on the patch. -/
theorem twistedOrbitalIntegral_representative (hR : IsOpen R) (hp : Continuous p)
    (hl : IsLocallyConstant fun x => (ω x : ℂ))
    {K : Set B} (hK : IsClopen K) (hKV : K ⊆ c.parameters)
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R)
    (t : c.parameters) (ht : t.val ∈ K) :
    weightedOrbitalIntegral ω (c.representative t : G) (c.weight_trivial_representative ω hω t)
      (M.quotient (c.representative t)) (c.modifyTest ω hω hR hp hl hK hKV Inv.inv f hf) =
    twistedOrbitalIntegral idG (c.representative t : G) (M.quotient (c.representative t)) f := by
  unfold weightedOrbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    let y := c.chart (t, leftQuotientMap c.centralizer x)
    have hy : p y.val ∈ K := (c.parameter _).symm ▸ ht
    have hy' : y.val.val = x⁻¹ * (c.representative t : G) * x := c.apply_mk t x
    rw [weightedOrbitFunction_mk]
    change (ω x : ℂ) * c.modifyTest ω hω hR hp hl hK hKV Inv.inv f hf
      (x⁻¹ * (c.representative t : G) * x) = f (x⁻¹ * (c.representative t : G) * x)
    rw [← hy', c.modifyTest_apply_of_mem ω hω hR hp hl hK hKV Inv.inv f hf y.val hy]
    change (ω x : ℂ) * ((c.conjugatorCharacter ω hω y)⁻¹ * f y.val.val) = f y.val.val
    rw [show c.conjugatorCharacter ω hω y = (ω x : ℂ) from c.conjugatorCharacter_chart_mk ω hω t x,
      ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero (ω x)), one_mul]

end RegularOrbitalChart

section Conjugation

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
variable {M : RegularOrbitalMeasures (MonoidHom.id G) μ R}

/-- With normalized quotient measures, conjugation by `x⁻¹` multiplies the weighted
orbital integral by the inverse of `ω x`. -/
theorem weightedOrbitalIntegral_normalized_conj (hM : M.IsNormalized) (ω : G →* Circle)
    (r : R) (x : G) (hx : x⁻¹ * r.val * x ∈ R)
    (hrω : ∀ y ∈ twistedCentralizer idG r.val, ω y = 1)
    (hsω : ∀ y ∈ twistedCentralizer idG (x⁻¹ * r.val * x), ω y = 1) (f : G → ℂ) :
    let s : R := ⟨x⁻¹ * r.val * x, hx⟩
    weightedOrbitalIntegral ω s.val hsω (M.quotient s) f =
      (ω x : ℂ)⁻¹ * weightedOrbitalIntegral ω r.val hrω (M.quotient r) f := by
  let s : R := ⟨twistedConj idG x r.val, hx⟩
  have hsω' : ∀ y ∈ twistedCentralizer idG s.val, ω y = 1 := hsω
  change weightedOrbitalIntegral ω s.val hsω' (M.quotient s) f = _
  obtain ⟨kr, hkr⟩ := hM r
  obtain ⟨ks, hks⟩ := hM s
  have hc := isClosed_twistedCentralizer idG continuous_id s.val
  let : LocallyCompactSpace (twistedCentralizer idG s.val) := hc.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer idG s.val) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let : (M.centralizer r).IsMulRightInvariant := M.rightInvariant r
  let : (M.centralizer s).IsMulRightInvariant := M.rightInvariant s
  let : (M.centralizer s).IsHaarMeasure := M.haar s
  let : (M.centralizer s).Regular := hks.symm ▸ inferInstanceAs ks.haar.Regular
  have hmap : M.centralizer s =
      Measure.map (twistedCentralizerConj idG r.val x) (M.centralizer r) := by
    rw [hkr, hks]
    exact (kr.map_haar ks _).symm
  have hcomp := isCompatible_map_twistedConj idG r.val x (M.centralizer r)
    (M.centralizer s) μ hmap (M.quotient r) (M.compatible r)
  let e := (twistedOrbitQuotientConj idG r.val x).toMeasurableEquiv
  have hν : M.quotient s = Measure.map (twistedOrbitQuotientConj idG r.val x) (M.quotient r) := by
    simpa only [one_smul] using (M.compatible s).eq_smul_of_subgroup_smul hc hcomp
      (c := 1) (one_smul ℝ≥0 _).symm
  change M.quotient s = Measure.map e (M.quotient r) at hν
  have hintegrand : (fun q => weightedOrbitFunction ω s.val hsω' f (e q)) =
      fun q => (ω x : ℂ)⁻¹ * weightedOrbitFunction ω r.val hrω f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change (ω (x⁻¹ * a) : ℂ) * f ((x⁻¹ * a)⁻¹ * (x⁻¹ * r.val * x) * (x⁻¹ * a)) =
        (ω x : ℂ)⁻¹ * ((ω a : ℂ) * f (a⁻¹ * r.val * a))
      rw [show (x⁻¹ * a)⁻¹ * (x⁻¹ * r.val * x) * (x⁻¹ * a) = a⁻¹ * r.val * a by group,
        map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_assoc]
  rw [hν]
  calc
    (∫ q, weightedOrbitFunction ω s.val hsω' f q ∂Measure.map e (M.quotient r)) =
        ∫ q, weightedOrbitFunction ω s.val hsω' f (e q) ∂M.quotient r := integral_map_equiv e _
    _ = _ := by
      rw [hintegrand, integral_const_mul]
      rfl

end Conjugation

section ChartProfiles

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
variable {M : RegularOrbitalMeasures (MonoidHom.id G) μ R}

open Classical in
/-- The weighted integral for a fixed family of quotient measures, extended by zero
where the centralizer is outside the character kernel. -/
def normalizedWeightedIntegral (M : RegularOrbitalMeasures idG μ R)
    (ω : G →* Circle) (f : G → ℂ) (r : R) : ℂ :=
  if h : ∀ t ∈ twistedCentralizer idG r.val, ω t = 1 then
    weightedOrbitalIntegral ω r.val h (M.quotient r) f
  else 0

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
theorem normalizedWeightedIntegral_of_trivial (ω : G →* Circle) (f : G → ℂ) (r : R)
    (hr : ∀ t ∈ twistedCentralizer idG r.val, ω t = 1) :
    normalizedWeightedIntegral M ω f r =
      weightedOrbitalIntegral ω r.val hr (M.quotient r) f := by
  rw [normalizedWeightedIntegral, dite_eq_left hr]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
/-- The value depends only on the test restricted to the conjugacy orbit. -/
theorem normalizedWeightedIntegral_congr_orbit (ω : G →* Circle) (r : R) {f g : G → ℂ}
    (h : ∀ x : G, f (x⁻¹ * r.val * x) = g (x⁻¹ * r.val * x)) :
    normalizedWeightedIntegral M ω f r = normalizedWeightedIntegral M ω g r := by
  unfold normalizedWeightedIntegral
  split
  · unfold weightedOrbitalIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, h x]
  · rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
@[simp]
theorem normalizedWeightedIntegral_zero (ω : G →* Circle) (r : R) :
    normalizedWeightedIntegral M ω 0 r = 0 := by
  unfold normalizedWeightedIntegral
  split
  · have h : weightedOrbitFunction ω r.val ‹_› 0 = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp
    simp [weightedOrbitalIntegral, h]
  · rfl

/-- Covariance for the normalized weighted integral at two points of the locus. -/
theorem normalizedWeightedIntegral_eq_of_conj (hM : M.IsNormalized) (ω : G →* Circle)
    {r s : R} {x : G} (hx : s.val = x⁻¹ * r.val * x)
    (hrω : ∀ t ∈ twistedCentralizer idG r.val, ω t = 1)
    (hsω : ∀ t ∈ twistedCentralizer idG s.val, ω t = 1) (f : G → ℂ) :
    normalizedWeightedIntegral M ω f s =
      (ω x : ℂ)⁻¹ * normalizedWeightedIntegral M ω f r := by
  have hmem : x⁻¹ * r.val * x ∈ R := hx ▸ s.property
  let s' : R := ⟨x⁻¹ * r.val * x, hmem⟩
  have hs : s' = s := Subtype.ext hx.symm
  have hs'ω : ∀ t ∈ twistedCentralizer idG s'.val, ω t = 1 := hs.symm ▸ hsω
  have h := weightedOrbitalIntegral_normalized_conj hM ω r x hmem hrω hs'ω f
  have heq : normalizedWeightedIntegral M ω f s' =
      (ω x : ℂ)⁻¹ * normalizedWeightedIntegral M ω f r := by
    simpa only [normalizedWeightedIntegral_of_trivial ω f s' hs'ω,
      normalizedWeightedIntegral_of_trivial ω f r hrω] using h
  rwa [hs] at heq

/-- In a chart, the integral at a point is the section value times the inverse
character of its conjugating coordinate. -/
theorem RegularOrbitalChart.normalizedWeightedIntegral_eq (c : RegularOrbitalChart idG p)
    (hM : M.IsNormalized) (ω : G →* Circle) (hω : ∀ t ∈ c.centralizer, ω t = 1)
    (f : G → ℂ) (r : R) (hr : p r ∈ c.parameters)
    (hωr : ∀ t ∈ twistedCentralizer idG r.val, ω t = 1) :
    normalizedWeightedIntegral M ω f r = (c.conjugatorCharacter ω hω ⟨r, hr⟩)⁻¹ *
      normalizedWeightedIntegral M ω f (c.representative ⟨p r, hr⟩) := by
  let t : c.parameters := ⟨p r, hr⟩
  let s := c.representative t
  obtain ⟨x, hx⟩ := c.exists_chart_mk r hr
  have heq : x⁻¹ * s.val * x = r.val := by
    have h := c.apply_mk t x
    rw [hx] at h
    exact h.symm
  have hsω := c.weight_trivial_representative ω hω t
  have hchar : c.conjugatorCharacter ω hω ⟨r, hr⟩ = (ω x : ℂ) := by
    rw [← hx, c.conjugatorCharacter_chart_mk]
  rw [hchar]
  exact normalizedWeightedIntegral_eq_of_conj hM ω heq.symm hsω hωr f

variable [T2Space B]

/-- Weighted regular orbital integrals pull back to a locally constant function on
any space of points whose centralizers lie in the character kernel. -/
theorem locallyConstant_normalizedWeightedIntegral_pullback
    (D : RegularOrbitalProfileData M p) (hM : M.IsNormalized)
    (hB : Langlands.Topology.HasCompactOpenNeighborhoodBasis B)
    (hcharts : ∀ r : R, ∃ c : RegularOrbitalChart idG p, p r ∈ c.parameters)
    (ω : G →* Circle) (hω : IsLocallyConstant fun x => (ω x : ℂ))
    (f : SchwartzBruhat G) (hf : Function.support f ⊆ R)
    {Y : Type*} [TopologicalSpace Y] (s : Y → R) (hs : Continuous s)
    (hωs : ∀ y t, t ∈ twistedCentralizer idG (s y).val → ω t = 1) :
    IsLocallyConstant (fun y => normalizedWeightedIntegral M ω f (s y)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y₀
  obtain ⟨c, hc⟩ := hcharts (s y₀)
  have hωc := c.weight_trivial_of_chartPoint ω (s y₀) hc (hωs y₀)
  obtain ⟨K, hy₀, hKo, hKc, hKV⟩ := hB (p (s y₀)) c.parameters (c.isOpen.mem_nhds hc)
  let hK : IsClopen K := ⟨hKc.isClosed, hKo⟩
  obtain ⟨P, _, hP⟩ := D.exists_profile
    (c.support_modifyTest ω hωc D.isOpen D.continuous hω hK hKV id f hf)
  let U : Set Y := (p ∘ s) ⁻¹' K
  have hU : IsOpen U := hKo.preimage (D.continuous.comp hs)
  let v (y : U) : (p ⁻¹' c.parameters : Set R) := ⟨s y.val, hKV y.property⟩
  have hv : Continuous v := (hs.comp continuous_subtype_val).subtype_mk _
  let L (y : U) := (c.conjugatorCharacter ω hωc (v y))⁻¹ * P (p (s y.val))
  have hL : IsLocallyConstant L :=
    ((c.locallyConstant_conjugatorCharacter ω hωc hω).comp_continuous hv).inv.mul
      (P.locallyConstant.comp_continuous (D.continuous.comp (hs.comp continuous_subtype_val)))
  have hform (y : U) : normalizedWeightedIntegral M ω f (s y.val) = L y := by
    have h := c.normalizedWeightedIntegral_eq hM ω hωc f (s y.val) (v y).property (hωs y.val)
    let t : c.parameters := ⟨p (s y.val), (v y).property⟩
    rw [normalizedWeightedIntegral_of_trivial ω f (c.representative t)
      (c.weight_trivial_representative ω hωc t),
      c.weightedOrbitalIntegral_representative ω hωc D.isOpen D.continuous hω hK hKV f hf t
        y.property,
      ← hP (c.representative t), c.representative_parameter] at h
    exact h
  obtain ⟨V, hVo, hVy, hV⟩ := hL.exists_open (⟨y₀, hy₀⟩ : U)
  refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val _ hVo, ⟨⟨y₀, hy₀⟩, hVy, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [hform y, hform ⟨y₀, hy₀⟩]
  exact hV y hy

end ChartProfiles

end Langlands.BaseChange

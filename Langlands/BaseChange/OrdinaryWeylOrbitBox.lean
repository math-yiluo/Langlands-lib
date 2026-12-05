import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.OrdinaryWeylTorusSlice
import Langlands.BaseChange.ConjugationBoxOrbitalIntegral
import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.HarmonicAnalysis.Basic

/-! # The Haar measure of a product box in an ordinary Weyl chart -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.WeylTorus

open Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open MeasureTheory Set _root_.Topology
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- An open subset of an ordinary Weyl chart has open image. -/
theorem isOpen_ordinaryOrbitMap_image (T : WeylTorus F n)
    {V D : Set (LeftQuotient T.val × T.regularPoints)}
    (hemb : IsOpenEmbedding (fun z : V => T.ordinaryOrbitMap z.val))
    (hD : IsOpen D) (hsub : D ⊆ V) :
    IsOpen (T.ordinaryOrbitMap '' D) := by
  have h := hemb.isOpenMap ((Subtype.val : V → _) ⁻¹' D) (hD.preimage continuous_subtype_val)
  convert h using 1
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, rfl⟩

/-- A compact open product inside a Weyl chart gives a test function by
taking the indicator of its image. -/
def ordinaryOrbitBoxTest (T : WeylTorus F n)
    {V : Set (LeftQuotient T.val × T.regularPoints)}
    (hemb : IsOpenEmbedding (fun z : V => T.ordinaryOrbitMap z.val))
    {A : Set (LeftQuotient T.val)} {B : Set T.regularPoints}
    (hA : IsOpen A) (hAc : IsCompact A) (hB : IsOpen B) (hBc : IsCompact B)
    (hsub : A ×ˢ B ⊆ V) (c : ℂ) : SchwartzBruhat (GeneralLinear n F) := by
  classical
  let S := T.ordinaryOrbitMap '' (A ×ˢ B)
  let f := S.indicator (fun _ => c)
  let : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  have hSo : IsOpen S := T.isOpen_ordinaryOrbitMap_image hemb (hA.prod hB) hsub
  have hSc : IsCompact S := (hAc.prod hBc).image T.continuous_ordinaryOrbitMap
  refine ⟨f, IsLocallyConstant.iff_exists_open _ |>.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · exact ⟨S, hSo, hx, fun y hy => by
        simp only [f, Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
    · exact ⟨Sᶜ, hSc.isClosed.isOpen_compl, hx, fun y hy => by
        simp only [f, Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩
  · apply HasCompactSupport.of_support_subset_isCompact hSc
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- On a conjugacy-separating torus neighbourhood, the orbital integral of the
indicator of a product box is its quotient volume times the torus indicator.
A weight that is one on the quotient coordinate leaves this value unchanged. -/
theorem integral_indicator_ordinaryOrbitMap_prod (T : WeylTorus F n)
    {U : Set T.regularPoints} (hinj : InjOn T.ordinaryOrbitMap (univ ×ˢ U))
    {A : Set (LeftQuotient T.val)} (hA : MeasurableSet A) {B : Set T.regularPoints}
    (hBU : B ⊆ U) {t : T.regularPoints} (ht : t ∈ U)
    (ν : Measure (LeftQuotient T.val)) (c : ℂ)
    (ω : LeftQuotient T.val → ℂ) (hω : ∀ q ∈ A, ω q = 1) :
    (∫ q, ω q * (T.ordinaryOrbitMap '' (A ×ˢ B)).indicator (fun _ => c)
      (T.ordinaryOrbitMap (q, t)) ∂ν) =
        B.indicator (fun _ => ν.real A • c) t := by
  classical
  have hmem (q : LeftQuotient T.val) :
      T.ordinaryOrbitMap (q, t) ∈ T.ordinaryOrbitMap '' (A ×ˢ B) ↔ q ∈ A ∧ t ∈ B := by
    constructor
    · rintro ⟨p, hp, he⟩
      have h : p = (q, t) := hinj ⟨mem_univ _, hBU hp.2⟩ ⟨mem_univ _, ht⟩ he
      subst h
      exact hp
    · intro h
      exact ⟨(q, t), h, rfl⟩
  by_cases htB : t ∈ B
  · rw [indicator_of_mem htB, ← integral_indicator_const c hA]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, indicator_of_mem ((hmem q).mpr ⟨hq, htB⟩), hω q hq, one_mul]
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq ((hmem q).mp h).1), mul_zero]
  · rw [indicator_of_notMem htB]
    calc
      _ = ∫ q : LeftQuotient T.val, (0 : ℂ) ∂ν := by
        apply integral_congr_ae
        filter_upwards with q
        rw [indicator_of_notMem (fun h => htB ((hmem q).mp h).2), mul_zero]
      _ = _ := by simp

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- In a Weyl chart, a box with constant discriminant density has ambient
measure given by that density times the two coordinate volumes. -/
theorem measure_ordinaryOrbitMap_prod
    (T : WeylTorus F n) (μ : Measure (GeneralLinear n F))
    (ν : Measure (LeftQuotient T.val)) (τ : Measure T.regularPoints) [SFinite τ]
    {V : Set (LeftQuotient T.val × T.regularPoints)}
    (hemb : IsOpenEmbedding (fun z : V => T.ordinaryOrbitMap z.val))
    (hmap : ((T.weightedOrdinaryOrbitMeasure ν τ T.discriminantWeight).restrict V).map
      T.ordinaryOrbitMap = μ.restrict (T.ordinaryOrbitMap '' V))
    {A : Set (LeftQuotient T.val)} {B : Set T.regularPoints} (hA : IsOpen A) (hB : IsOpen B)
    (hsub : A ×ˢ B ⊆ V) (w : ℝ≥0) (hw : ∀ t ∈ B, T.discriminantWeight t = w) :
    IsOpen (T.ordinaryOrbitMap '' (A ×ˢ B)) ∧
      μ (T.ordinaryOrbitMap '' (A ×ˢ B)) = (w : ℝ≥0∞) * (ν A * τ B) := by
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  let D := A ×ˢ B
  let p := T.ordinaryOrbitMap
  have ho : IsOpen D := hA.prod hB
  have hp : Measurable p := T.continuous_ordinaryOrbitMap.measurable
  have hImage : IsOpen (p '' D) := T.isOpen_ordinaryOrbitMap_image hemb ho hsub
  refine ⟨hImage, ?_⟩
  have hpre : p ⁻¹' (p '' D) ∩ V = D := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, he⟩, hz⟩
      have hEq : (⟨y, hsub hy⟩ : V) = ⟨z, hz⟩ := hemb.injective he
      have hyz : y = z := congrArg Subtype.val hEq
      rw [← hyz]
      exact hy
    · exact fun hz => ⟨⟨z, hz, rfl⟩, hsub hz⟩
  have hm := congrArg (fun m : Measure (GeneralLinear n F) => m (p '' D)) hmap
  change (((T.weightedOrdinaryOrbitMeasure ν τ T.discriminantWeight).restrict V).map p) (p '' D) =
    (μ.restrict (p '' V)) (p '' D) at hm
  rw [Measure.map_apply hp hImage.measurableSet,
    Measure.restrict_apply (hp hImage.measurableSet), hpre,
    Measure.restrict_apply hImage.measurableSet,
    inter_eq_left.mpr (image_mono hsub)] at hm
  rw [← hm]
  change ((ν.prod τ).withDensity fun z => (T.discriminantWeight z.2 : ℝ≥0∞)) D =
    (w : ℝ≥0∞) * (ν A * τ B)
  rw [withDensity_apply _ ho.measurableSet,
    setLIntegral_congr_fun ho.measurableSet
      (show ∀ z ∈ D, (T.discriminantWeight z.2 : ℝ≥0∞) = (w : ℝ≥0∞) from
        fun z hz => congrArg (fun c : ℝ≥0 => (c : ℝ≥0∞)) (hw z.2 hz.2)),
    lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)] in
/-- The conjugation box of a set of regular torus points is the Weyl image of the
product of the image of the subgroup with that set. -/
theorem conjugationBox_eq_image (T : WeylTorus F n) (K : Subgroup (GeneralLinear n F))
    (B : Set T.regularPoints) :
    conjugationBox K ((fun t : T.regularPoints => t.val.val) '' B) =
      T.ordinaryOrbitMap '' ((leftQuotientMap T.val '' (K : Set (GeneralLinear n F))) ×ˢ B) := by
  ext x
  constructor
  · rintro ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(leftQuotientMap T.val k, t), ⟨⟨k, hk, rfl⟩, ht⟩, rfl⟩
  · rintro ⟨⟨q, t⟩, ⟨⟨k, hk, rfl⟩, ht⟩, rfl⟩
    exact ⟨k, hk, t.val.val, ⟨t, ht, rfl⟩, rfl⟩

/-- The Haar measure of a conjugation box inside a Weyl chart, for a compact open
subgroup and a torus set of constant discriminant weight. The quotient factor is
the mass of the subgroup divided by the mass of its intersection with the torus. -/
theorem measure_conjugationBox (T : WeylTorus F n) (μ : Measure (GeneralLinear n F))
    [μ.IsHaarMeasure] [μ.Regular] (μT : Measure T.val) [μT.IsHaarMeasure] [μT.Regular]
    [μT.IsMulRightInvariant] (ν : Measure (LeftQuotient T.val))
    (hν : IsCompatible T.val μ μT ν)
    {V : Set (LeftQuotient T.val × T.regularPoints)}
    (hemb : IsOpenEmbedding (fun z : V => T.ordinaryOrbitMap z.val))
    (hmap : ((T.weightedOrdinaryOrbitMeasure ν (μT.comap Subtype.val)
      T.discriminantWeight).restrict V).map T.ordinaryOrbitMap =
        μ.restrict (T.ordinaryOrbitMap '' V))
    (K : OpenSubgroup (GeneralLinear n F)) (hK : IsCompact (K : Set (GeneralLinear n F)))
    {B : Set T.regularPoints} (hB : IsOpen B)
    (hsub : (leftQuotientMap T.val '' (K : Set (GeneralLinear n F))) ×ˢ B ⊆ V) (w : ℝ≥0)
    (hw : ∀ t ∈ B, T.discriminantWeight t = w) :
    IsOpen (conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' B)) ∧
      μ (conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' B)) =
        (w : ℝ≥0∞) * (μ (K : Set (GeneralLinear n F)) /
          μT {h | (h : GeneralLinear n F) ∈ K} * μT.comap Subtype.val B) := by
  let : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  let : LocallyCompactSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : SFinite (μT.comap (Subtype.val : T.regularPoints → T.val)) :=
    T.sFinite_comap_regularPoints μT
  have hA : IsOpen (leftQuotientMap T.val '' (K : Set (GeneralLinear n F))) :=
    (leftQuotient_isOpenQuotientMap T.val).isOpenMap _ K.isOpen
  obtain ⟨ho, hμ⟩ := T.measure_ordinaryOrbitMap_prod μ ν (μT.comap Subtype.val) hemb hmap
    hA hB hsub w hw
  have hmass : ν (leftQuotientMap T.val '' (K : Set (GeneralLinear n F))) =
      μ (K : Set (GeneralLinear n F)) / μT {h | (h : GeneralLinear n F) ∈ K} := by
    have h := IsCompatible.measure_compactOpenDoubleCoset T.val μ μT
      T.isClosed_subgroup K hK ν hν 1
    rw [compactOpenDoubleCoset_mk] at h
    simpa only [one_mul, inv_one, mul_one] using h
  rw [conjugationBox_eq_image]
  exact ⟨ho, hμ.trans (by rw [hmass])⟩

/-- The integral of a constant on a conjugation box in a Weyl chart. -/
theorem integral_conjugationBox (T : WeylTorus F n) (μ : Measure (GeneralLinear n F))
    [μ.IsHaarMeasure] [μ.Regular] (μT : Measure T.val) [μT.IsHaarMeasure] [μT.Regular]
    [μT.IsMulRightInvariant] (ν : Measure (LeftQuotient T.val))
    (hν : IsCompatible T.val μ μT ν)
    {V : Set (LeftQuotient T.val × T.regularPoints)}
    (hemb : IsOpenEmbedding (fun z : V => T.ordinaryOrbitMap z.val))
    (hmap : ((T.weightedOrdinaryOrbitMeasure ν (μT.comap Subtype.val)
      T.discriminantWeight).restrict V).map T.ordinaryOrbitMap =
        μ.restrict (T.ordinaryOrbitMap '' V))
    (K : OpenSubgroup (GeneralLinear n F)) (hK : IsCompact (K : Set (GeneralLinear n F)))
    {B : Set T.regularPoints} (hB : IsOpen B)
    (hsub : (leftQuotientMap T.val '' (K : Set (GeneralLinear n F))) ×ˢ B ⊆ V) (w : ℝ≥0)
    (hw : ∀ t ∈ B, T.discriminantWeight t = w) (a : ℂ) :
    (∫ x, (conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' B)).indicator
        (fun _ => a) x ∂μ) =
      ((w : ℝ≥0∞) * (μ (K : Set (GeneralLinear n F)) /
          μT {h | (h : GeneralLinear n F) ∈ K} * μT.comap Subtype.val B)).toReal • a := by
  obtain ⟨ho, hμ⟩ := T.measure_conjugationBox μ μT ν hν hemb hmap K hK hB hsub w hw
  rw [integral_indicator_const a ho.measurableSet, measureReal_def, hμ]

end Langlands.BaseChange.WeylTorus

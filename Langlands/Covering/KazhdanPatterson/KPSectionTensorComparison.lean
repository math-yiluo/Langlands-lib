import Langlands.Covering.KazhdanPatterson.KPSectionSliceFactors
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitalDensity

/-! # Orbital comparison of averaged tensors and extraction at a single place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "P" => kpTraceCoverSplit D C.levels C.proj
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "τ" => (D).localCocycle

local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Tensors" => ∀ w : V, (L) w → ℂ
local notation "Covers" => ∀ w : V, (τ w).Extension → ℂ
local notation "Measures" => fun x : X => ∀ w : V, Measure (LeftQuotient (Z ((B) w x)))

open Filter
open private select_places from Langlands.Covering.KazhdanPatterson.KPTraceFactoredPair
private local instance : MeasurableSpace ℝ≥0ˣ := borel _

/-- Analytic and tail hypotheses on the full adelic tests before averaging. -/
def KPSectionTensorPair (f : Tensors) (u : Covers) : Prop :=
  letI := C.topology
  letI := (D).adelicTopology
  Continuous (linearTensor Q f) ∧ HasCompactSupport (linearTensor Q f) ∧
  Continuous ((D).restrictedTensor u) ∧ HasCompactSupport ((D).restrictedTensor u) ∧
  (D).IsGenuineLocalFactors C.ε.val⁻¹ u ∧
  ∀ᶠ w in cofinite, (∀ b, f w b = if b ∈ (I) w then 1 else 0) ∧ u w = kpTraceTailUnit D C.ε.val w

variable (hr : 0 < r)

/-- The split average comparison for a tensor pair, with the power map scalar. -/
def KPSectionTensorRelation [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (f : Tensors) (u : Covers)
    (x : X) (hx : IsRegularElliptic (x ^ n)) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  KPSectionOrbitRelation C hr μ
    (kpTraceNormalizedSplit (kpTraceNormSplit hr.ne').symm α 1 (linearTensor Q f))
    (kpTraceNormalizedSplit (P hr.ne' hA) α 1 ((D).restrictedTensor u))
    (kpSectionSplitScale n α) x hx

variable (n) in
/-- The linear orbital integral integrated over the positive split coordinate. -/
def kpSectionLinearPeriod (α : Measure ℝ≥0ˣ) (x : X)
    (ω : Measure (LeftQuotient (Z (R x)))) (f : Tensors) : ℂ :=
  ∫ t, ∫ y, twistedOrbitFunction (MonoidHom.id _) (R x)
    (fun g => linearTensor Q f (kpTraceNormSplit hr.ne' (t, g))) y ∂ω ∂α

/-- A replacement of the linear factor at one finite place detecting the chosen orbit. -/
def KPSectionCalibration (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) (x : X)
    (ω : Measure (LeftQuotient (Z (R x)))) (v : FinitePlace K) (f : Tensors) : Prop :=
  ∃ f₀ : Tensors, (∀ w, w ≠ .inl v → f₀ w = f w) ∧ kpSectionLinearPeriod n hr α x ω f₀ ≠ 0

private theorem compare_products {ι : Type} [DecidableEq ι] {T : Finset ι} {i : ι} (hi : i ∈ T)
    (α : Measure ℝ≥0ˣ) (a : ℂ) (F U F₀ : ℝ≥0ˣ → ι → ℂ)
    (hm : ∀ t w, w ∈ T → w ≠ i → F t w = U t w)
    (hc : ∀ t w, w ≠ i → F₀ t w = F t w)
    (hf : ∀ t, F t i = F 1 i) (hu : ∀ t, U t i = U 1 i) (hf₀ : ∀ t, F₀ t i = F₀ 1 i)
    (he : (∫ t, (∏ w ∈ T, F t w) * a ∂α) = ∫ t, (∏ w ∈ T, U t w) * a ∂α)
    (hp : (∫ t, (∏ w ∈ T, F₀ t w) * a ∂α) ≠ 0) : F 1 i = U 1 i := by
  let J : ℂ := ∫ t, (∏ w ∈ T.erase i, F t w) * a ∂α
  have h (g : ℝ≥0ˣ → ι → ℂ) (hg : ∀ t, g t i = g 1 i)
      (heq : ∀ t w, w ∈ T → w ≠ i → g t w = F t w) :
      (∫ t, (∏ w ∈ T, g t w) * a ∂α) = g 1 i * J := by
    unfold J
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [← Finset.mul_prod_erase T (g t) hi, hg t, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro w hw
    exact heq t w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
  rw [h F₀ hf₀ (fun t w _ hw => hc t w hw)] at hp
  rw [h F hf (fun _ _ _ _ => rfl), h U hu (fun t w hw hne => (hm t w hw hne).symm)] at he
  exact mul_right_cancel₀ (right_ne_zero_of_mul hp) he

section
variable [T2Space (AdelicGL K r)] [LocallyCompactSpace (AdelicGL K r)]
  [SecondCountableTopology (AdelicGL K r)]
  [T2Space (AdelicGL.determinantNormOne K r)] [LocallyCompactSpace (AdelicGL.determinantNormOne K r)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K r)]
  [MeasurableSpace (AdelicGL.determinantNormOne K r)] [BorelSpace (AdelicGL.determinantNormOne K r)]
  (μ : Measure (AdelicGL.determinantNormOne K r)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

set_option maxHeartbeats 1600000 in
/-- Local matching on every translated slice implies the averaged orbital relation. -/
theorem kpSectionTensorRelation_of_match {f : Tensors} {u : Covers} (h : KPSectionTensorPair C f u)
    {x : X} (hx : IsRegularElliptic (x ^ n))
    (z : (D).RestrictedLocalCovers) (hz : (D).coverMap z = σ (x ^ n))
    (hm : ∀ t w, kpTracePlaceMatch D w x (z w)
      (kpSectionLinearSlice w t (f w)) (kpSectionCoverSlice C w t (u w))) :
    KPSectionTensorRelation C hr μ α f u x hx := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨h₁,h₂,h₃,h₄,hg,ht⟩ := h
  obtain ⟨S₀,h₀⟩ := select_places ht
  obtain ⟨S₁,hS⟩ := exists_kpSectionSliceFactors C hr.ne' (μ := μ) hx.1 z hz
  apply (kpSectionOrbitRelation_split_iff C hr μ α x hx h₁ h₂ h₃ h₄).mpr
  intro b
  obtain ⟨m,a,hm',hl,hu⟩ := hS (S₀ ∪ S₁) Finset.subset_union_right b
  have hs := h₀ (S₀ ∪ S₁) Finset.subset_union_left
  apply integral_congr_ae
  filter_upwards with t
  rw [hl t f (fun w hw => (hs w hw).1), hu t u hg (fun w hw => (hs w hw).2)]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  exact hm t w (m w) (hm' w hw).2.1 (hm' w hw).2.2

set_option maxHeartbeats 2400000 in
/-- At a calibrated finite place, matching away from that place and the averaged
orbital relation give the local equality in a nonzero quotient measure. -/
theorem kpSectionTensorRelation_extract (v : FinitePlace K) {f : Tensors} {u : Covers}
    (h : KPSectionTensorPair C f u) {x : X} (hx : IsRegularElliptic (x ^ n))
    (z : (D).RestrictedLocalCovers) (hz : (D).coverMap z = σ (x ^ n))
    (hm : ∀ t w, w ≠ .inl v → kpTracePlaceMatch D w x (z w)
      (kpSectionLinearSlice w t (f w)) (kpSectionCoverSlice C w t (u w)))
    (he : KPSectionTensorRelation C hr μ α f u x hx)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ)
    (hc : KPSectionCalibration hr n α x b.orbital v f) :
    ∃ ν : Measure (LeftQuotient (Z ((B) (.inl v) x))), ν ≠ 0 ∧ ν.Regular ∧
      (∀ g, MeasurePreserving (rightTranslate _ g) ν ν) ∧
      (kpTracePlaceWeyl x (.inl v) : ℂ) * orbitalIntegral ((B) (.inl v) x) ν (f (.inl v)) =
      (kpTracePlaceWeyl (x ^ n) (.inl v) : ℂ) * coverOrbitalIntegral (τ (.inl v)) ((B) (.inl v) x)
        (z (.inl v)) ν (u (.inl v)) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨h₁,h₂,h₃,h₄,hg,ht⟩ := h
  obtain ⟨S₀,h₀⟩ := select_places ht
  obtain ⟨S₁,hS⟩ := exists_kpSectionSliceFactors C hr.ne' (μ := μ) hx.1 z hz
  let S := insert v (S₀ ∪ S₁)
  let T := kpSelectedCoverPlaces S
  have hv : Sum.inl v ∈ T := Finset.inl_mem_disjSum.mpr (Finset.mem_insert_self _ _)
  obtain ⟨m,a,hm',hl,hu⟩ := hS S (Finset.subset_union_right.trans (Finset.subset_insert _ _)) b
  have hs := h₀ S (Finset.subset_union_left.trans (Finset.subset_insert _ _))
  obtain ⟨f₀,hf₀,hp⟩ := hc
  have h₅ := (kpSectionOrbitRelation_split_iff C hr μ α x hx h₁ h₂ h₃ h₄).mp he b
  have h₆ (t : ℝ≥0ˣ) := hl t f (fun w hw => (hs w hw).1)
  have h₇ (t : ℝ≥0ˣ) := hu t u hg (fun w hw => (hs w hw).2)
  have h₈ (t : ℝ≥0ˣ) := hl t f₀ (fun w hw => by
    rw [hf₀ w (by rintro rfl; exact hw hv)]
    exact (hs w hw).1)
  unfold kpSectionLinearPeriod at hp
  simp_rw [h₈] at hp
  simp_rw [h₆,h₇] at h₅
  obtain ⟨hne,hreg,hright⟩ := hm' _ hv
  refine ⟨m _,hne,hreg,hright,?_⟩
  have hres := compare_products hv α a
    (fun t w => kpSectionLinearFactor x w (m w) t (f w))
    (fun t w => kpSectionCoverFactor C x w (z w) (m w) t (u w))
    (fun t w => kpSectionLinearFactor x w (m w) t (f₀ w))
    (fun t w hw hne => hm t w hne (m w) (hm' w hw).2.1 (hm' w hw).2.2)
    (fun t w hne => by rw [hf₀ w hne])
    (fun t => by simp only [kpSectionLinearFactor, kpSectionLinearSlice_finite])
    (fun t => by simp only [kpSectionCoverFactor, kpSectionCoverSlice_finite])
    (fun t => by simp only [kpSectionLinearFactor, kpSectionLinearSlice_finite]) h₅ hp
  simpa only [kpSectionLinearFactor, kpSectionCoverFactor, kpSectionLinearSlice_finite,
    kpSectionCoverSlice_finite] using hres

end
end Langlands.KazhdanPatterson

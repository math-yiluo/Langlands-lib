import Langlands.Covering.KazhdanPatterson.KPSectionTensorComparison

/-! # Detecting an orbit in the split linear period -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands Filter
open TraceFormula Global KTheory AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open private scalarSection from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private apply_orbit from Langlands.Covering.KazhdanPatterson.KPSectionSplitOrbit

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
private local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let : LocallyCompactSpace { a : ℝ // 0 < a } := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace

private theorem nonneg_div_finprod {ι : Type*} {a b : ι → ℂ}
    (ha : Function.HasFiniteMulSupport a) (hb : Function.HasFiniteMulSupport b)
    (h : ∀ i, ∃ s : ℝ, 0 ≤ s ∧ a i / b i = s) :
    0 ≤ ((∏ᶠ i, a i) / ∏ᶠ i, b i).re := by
  let S := (Set.Finite.union ha hb).toFinset
  have h₁ : Function.mulSupport a ⊆ S := fun i hi => (Set.Finite.mem_toFinset _).mpr (.inl hi)
  have h₂ : Function.mulSupport b ⊆ S := fun i hi => (Set.Finite.mem_toFinset _).mpr (.inr hi)
  choose s hs hq using h
  rw [finprod_eq_prod_of_mulSupport_subset _ h₁, finprod_eq_prod_of_mulSupport_subset _ h₂,
    ← Finset.prod_div_distrib]
  simp_rw [hq, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => hs i

private theorem integral_ne_zero_of_div {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    {F : Y → ℂ} (hc : Continuous F) (hk : HasCompactSupport F) (y : Y)
    (hy : F y ≠ 0) (hp : ∀ z, 0 ≤ (F z / F y).re) : (∫ z, F z ∂ν) ≠ 0 := by
  have hi := (hc.integrable_of_hasCompactSupport hk (μ := ν)).div_const (F y)
  have h : 0 < ((∫ z, F z ∂ν) / F y).re := by
    rw [← integral_div]
    refine lt_of_lt_of_eq ?_ (integral_re hi)
    apply integral_pos_of_integrable_nonneg_nonzero (x := y)
      (Complex.continuous_re.comp (hc.div_const _)) hi.re hp
    simp [div_self hy]
  intro he
  simp [he] at h

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "X" => RationalGL K r
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Tensors" => ∀ w : V, (L) w → ℂ

/-- Each factor is nonzero at the chosen point and has constant phase wherever
it is nonzero along all split translates of the conjugacy class. -/
def KPSectionOrbitDetection (x : X) (f : Tensors) : Prop :=
  ∀ w, f w ((B) w x) ≠ 0 ∧ ∀ t g, ∃ s : ℝ, 0 ≤ s ∧
    kpSectionLinearSlice w t (f w) (g⁻¹ * (B) w x * g) / f w ((B) w x) = s

private theorem finite_values {f : Tensors} (ht : ∀ᶠ w in cofinite, ∀ b ∈ J w, f w b = 1)
    (g : G) : Function.HasFiniteMulSupport fun w => f w ((Q).symm g w) := by
  apply eventually_cofinite.mp
  filter_upwards [ht, ((Q).symm g).eventually] with w hw hg
  exact hw _ hg

private theorem eval_split_orbit (hr : 0 < r) (w : V) (t : ℝ≥0ˣ) (g : H) (x : X) :
    E w (kpTraceNormSplit hr.ne' (t, g⁻¹ * R x * g)) =
      kpSectionScalar r w t * ((E w g.val)⁻¹ * (B) w x * E w g.val) := by
  change E w ((scalarSection t : G) * (g⁻¹ * R x * g).val) = _
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_mul, map_inv,
    show (R x).val = AdelicGL.rational K r x from rfl, kpAdelicGLEval_rational]
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
/-- Detection at each place suffices for nonvanishing after integration over
both the split coordinate and the global conjugacy orbit. -/
theorem kpSectionLinearPeriod_ne_zero (hr : 0 < r) [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] {x : X} (hx : IsRegularElliptic (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) {f : Tensors}
    (hc : Continuous (linearTensor Q f)) (hk : HasCompactSupport (linearTensor Q f))
    (ht : ∀ᶠ w in cofinite, ∀ a ∈ J w, f w a = 1) (hd : KPSectionOrbitDetection x f) :
    kpSectionLinearPeriod n hr α x b.orbital f ≠ 0 := by
  let j := twistedOrbitFunction (MonoidHom.id H) (R x) id
  have hl : Topology.IsClosedEmbedding j :=
    isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id H) continuous_id (R x)
      (isClosed_normOneRationalConjugacyOrbit K r hr.ne' x (kpTrace_elliptic_of_power x hx).1 (R x) rfl)
  let := hl.locallyCompactSpace
  let := hl.isEmbedding.secondCountableTopology
  let := b.rightInvariant
  let := b.orbital_compatible.regular
  let := b.orbital_compatible.isOpenPosMeasure
  have : SigmaFinite b.orbital := by infer_instance
  let k : ℝ≥0ˣ × LeftQuotient (Z (R x)) → G := fun y => kpTraceNormSplit hr.ne' (y.1, j y.2)
  have he : Topology.IsClosedEmbedding k := (kpTraceNormSplit hr.ne').toHomeomorph.isClosedEmbedding.comp
    (Topology.IsClosedEmbedding.id.prodMap hl)
  let y : ℝ≥0ˣ × LeftQuotient (Z (R x)) := (1, Quotient.mk _ (1 : H))
  have hy : k y = (R x).val := by
    change kpTraceNormSplit hr.ne' (1, (1 : H)⁻¹ * R x * 1) = _
    rw [inv_one, one_mul, mul_one, kpTraceNormSplit_one]
  have h₁ := hc.comp he.continuous
  have h₂ := hk.comp_isClosedEmbedding he
  unfold kpSectionLinearPeriod
  simp only [apply_orbit]
  have hi := h₁.integrable_of_hasCompactSupport h₂ (μ := α.prod b.orbital)
  refine ne_of_eq_of_ne (integral_prod _ hi).symm ?_
  apply integral_ne_zero_of_div (α.prod b.orbital) h₁ h₂ y
  · rw [Function.comp_apply, hy, linearTensor]
    apply finprod_ne_zero
    intro w
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply]
    change f w (E w (AdelicGL.rational K r x)) ≠ 0
    rw [kpAdelicGLEval_rational]
    exact (hd w).1
  · rintro ⟨t,z⟩
    induction z using Quotient.inductionOn with
    | h g =>
      rw [Function.comp_apply, Function.comp_apply, hy, linearTensor, linearTensor]
      apply nonneg_div_finprod (finite_values ht _) (finite_values ht _)
      intro w
      simp only [kpNumberFieldAdelicLinearHomeomorph_symm_apply, k, j, twistedOrbitFunction_mk,
        MonoidHom.id_apply, id_eq, eval_split_orbit hr w t g x,
        show (R x).val = AdelicGL.rational K r x from rfl, kpAdelicGLEval_rational]
      exact (hd w).2 t (E w g.val)

end Langlands.KazhdanPatterson

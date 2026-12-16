import Langlands.Covering.KazhdanPatterson.KPSectionOperatorComparison
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSplit
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-! # Split averages on regular elliptic power orbits -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global GroupScheme
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear (scalar determinant)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open scoped NNReal
open private positiveUnitPower from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
private local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let : LocallyCompactSpace { a : ℝ // 0 < a } := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace

private def splitPower (n : ℕ) [NeZero n] : ℝ≥0ˣ ≃ₜ* ℝ≥0ˣ :=
  { (positiveUnitPower n (NeZero.ne n)) with map_mul' := fun x y => mul_pow x y n }

/-- Scalar of the image of multiplicative Haar measure by the power map. -/
def kpSectionSplitScale (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] : ℂ :=
  letI := (splitPower n).isHaarMeasure_map α
  ((Measure.haarScalarFactor (α.map (splitPower n)) α : ℝ) : ℂ)

theorem kpSectionSplitScale_ne_zero (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] :
    kpSectionSplitScale n α ≠ 0 := by
  have := (splitPower n).isHaarMeasure_map α
  have hp := Measure.haarScalarFactor_pos_of_isHaarMeasure (α.map (splitPower n)) α
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hp.ne')

theorem kpSection_integral_pow (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (f : ℝ≥0ˣ → ℂ) :
    (∫ t, f (t ^ n) ∂α) = kpSectionSplitScale n α * ∫ t, f t ∂α := by
  have := (splitPower n).isHaarMeasure_map α
  have h : (∫ t, f t ∂α.map (splitPower n)) = ∫ t, f (t ^ n) ∂α :=
    integral_map_equiv (splitPower n).toHomeomorph.toMeasurableEquiv f
  rw [Measure.isMulLeftInvariant_eq_smul (α.map (splitPower n)) α,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at h
  exact h.symm

private theorem integral_split {Y M Q : Type*} [Group Y] [TopologicalSpace Y] [Group M]
    [TopologicalSpace M] [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [SecondCountableTopology Q] (e : Y ≃ₜ* ℝ≥0ˣ × M) (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (j : Q → M) (hj : Topology.IsClosedEmbedding j) (ν : Measure Q) [SigmaFinite ν]
    [IsFiniteMeasureOnCompacts ν] {k : Y → ℂ} (hk : Continuous k) (hc : HasCompactSupport k) :
    (∫ q, kpTraceNormalizedSplit e α 1 k (j q) ∂ν) =
      ∫ t, ∫ q, k (e.symm (t, j q)) ∂ν ∂α := by
  have hg : Topology.IsClosedEmbedding (fun p : Q × ℝ≥0ˣ => e.symm (p.2, j p.1)) :=
    e.symm.toHomeomorph.isClosedEmbedding.comp ((Homeomorph.prodComm _ _).isClosedEmbedding.comp
      (hj.prodMap Topology.IsClosedEmbedding.id))
  have hi : Integrable (Function.uncurry fun (q : Q) (t : ℝ≥0ˣ) => k (e.symm (t, j q))) (ν.prod α) :=
    (hk.comp hg.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding hg)
  simp only [kpTraceNormalizedSplit, kpTraceSplitAverage, inv_one, one_mul]
  exact integral_integral_swap hi

private theorem apply_orbit {Y : Type*} [Group Y] (x : Y) (f : Y → ℂ)
    (z : LeftQuotient (twistedCentralizer (MonoidHom.id _) x)) :
    twistedOrbitFunction (MonoidHom.id _) x f z = f (twistedOrbitFunction (MonoidHom.id _) x id z) := by
  induction z using Quotient.inductionOn with
  | h g => rfl

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "E" => (D).cocycle.Extension
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "P" => kpTraceCoverSplit D C.levels C.proj

set_option maxHeartbeats 1800000 in
/-- For split averages the common orbital relation with the power-map scalar
is equivalent to comparing the integrated slices at `t` and `t ^ n`. -/
theorem kpSectionOrbitRelation_split_iff (hr : 0 < r) [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (x : X) (hx : IsRegularElliptic (x ^ n)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ {k : G → ℂ} {u : E → ℂ}, Continuous k → HasCompactSupport k → Continuous u → HasCompactSupport u →
    (KPSectionOrbitRelation C hr ν (kpTraceNormalizedSplit (kpTraceNormSplit hr.ne').symm α 1 k)
      (kpTraceNormalizedSplit (P hr.ne' hA) α 1 u) (kpSectionSplitScale n α) x hx ↔
    ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
      (∫ t, ∫ z, twistedOrbitFunction (MonoidHom.id _) (R x)
        (fun g => k (kpTraceNormSplit hr.ne' (t, g))) z ∂b.orbital ∂α) =
      ∫ t, ∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 x hx.1
        (kpTrace_good_power C hx.1) (fun g => u ((P hr.ne' hA).symm (t ^ n, g))) z ∂b.orbital ∂α) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro k u hk hc hu hu'
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  let e := kpTraceOrbitHomeomorph D σ hσ hr.ne' C.levels C.proj 1 x hx.1 (kpTrace_good_power C hx.1)
  let a := q (σ (scalar 1 * x ^ n))
  have ha : IsClosed (Set.range fun g : M => twistedConj (MonoidHom.id _) g a) := by
    dsimp only [a]
    rw [map_one, one_mul]
    exact (kpSplitCentreRational_compact_closed D σ hσ C.levels C.proj hr.ne' hA _ hx).2
  have hl := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id H) continuous_id (R x)
    (isClosed_normOneRationalConjugacyOrbit K r hr.ne' x (kpTrace_elliptic_of_power x hx).1 (R x) rfl)
  let j : LeftQuotient (twistedCentralizer (MonoidHom.id _) (R x)) → M :=
    fun z => twistedOrbitFunction (MonoidHom.id M) a id (e.symm z)
  have hb : Topology.IsClosedEmbedding j :=
    (isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id M) continuous_id a ha).comp
      e.symm.isClosedEmbedding
  have apply_proj (f : M → ℂ) (z : LeftQuotient (twistedCentralizer (MonoidHom.id _) (R x))) :
      kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 x hx.1
        (kpTrace_good_power C hx.1) f z = f (j z) := apply_orbit a f (e.symm z)
  let := hl.locallyCompactSpace
  let := hl.isEmbedding.secondCountableTopology
  unfold KPSectionOrbitRelation
  apply forall_congr'
  intro b
  let := b.rightInvariant
  let := b.orbital_compatible.regular
  have : SigmaFinite b.orbital := by infer_instance
  have h₁ := integral_split (kpTraceNormSplit hr.ne').symm α _ hl b.orbital hk hc
  have h₂ := integral_split (P hr.ne' hA) α j hb b.orbital hu hu'
  have h₃ := kpSection_integral_pow n α (fun t => ∫ z, u ((P hr.ne' hA).symm (t, j z)) ∂b.orbital)
  apply iff_of_eq
  apply congr (congrArg Eq ?_) ?_
  · simp only [apply_orbit]
    exact h₁
  · exact (congrArg (kpSectionSplitScale n α * ·) ((integral_congr_ae
      (Filter.Eventually.of_forall (apply_proj _))).trans h₂)).trans (h₃.symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun t =>
          integral_congr_ae (Filter.Eventually.of_forall fun z =>
            (apply_proj (fun g => u ((P hr.ne' hA).symm (t ^ n, g))) z).symm))))

end Langlands.KazhdanPatterson

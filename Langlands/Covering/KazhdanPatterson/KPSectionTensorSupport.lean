import Langlands.Covering.KazhdanPatterson.KPSectionPowerDetector
import Langlands.Covering.KazhdanPatterson.KPSectionTensorTrace
import Langlands.Covering.KazhdanPatterson.KPTraceTensorSupportAt
import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution

/-! # From finite support restrictions to an expansion of tensor traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3500

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter Global TraceFormula KTheory BaseChange JacquetLanglands
open kpTraceCentreCoordinates
open GeneralLinear (determinant)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "τ" => (D).localCocycle
local notation "Tensors" => ∀ w : V, (L) w → ℂ
local notation "Covers" => ∀ w : V, (τ w).Extension → ℂ

local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "I" => fun v => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings (K := K) (.inl v))

variable (hr : 0 < r) (α : Measure ℝ≥0ˣ)
local notation "F" => kpTraceAdelicLinearTest hr.ne' n α 1
local notation "U" => kpTraceAdelicCoverTest D C.levels C.proj hr.ne' hA α 1
local notation "π" => kpSplitCentreQuotientProjection D hr.ne'

/-- At one place require regular elliptic powers and projections. Away from
finitely many places require integral projections, with power determinant at
a collection of places detecting powers in the resulting Selmer group. -/
def KPSectionTensorSupport (f : Tensors) (u : Covers) : Prop :=
  (∃ w : Global.FinitePlace K,
    (∀ g, f (.inl w) g ≠ 0 → IsRegularElliptic (g ^ n)) ∧
    (∀ z, u (.inl w) z ≠ 0 → IsRegularElliptic z.right)) ∧
  ∃ S T : Finset (Global.FinitePlace K), IsKPSectionPowerDetector n S T ∧
    (∀ v ∉ S, ∀ z, u (.inl v) z ≠ 0 → z.right ∈ (I) v) ∧
    (∀ v ∈ T, ∀ z, u (.inl v) z ≠ 0 → ∃ a, a ^ n = determinant z.right)

set_option maxHeartbeats 1100000 in
/-- The finite conditions imply the support hypotheses for the rational expansion. -/
theorem KPSectionTensorSupport.rational {f : Tensors} {u : Covers}
    (h : KPSectionTensorSupport C f u)
    (hf : letI := C.topology; kpTraceTensorFactors D C.ε.val f u) :
    letI := C.topology
    letI := C.group
    (∀ x : X, (∃ g : H, F f (g⁻¹ * R x * g) ≠ 0) → IsRegularElliptic (x ^ n)) ∧
    (∀ x : X, (∃ g : M, U u (g⁻¹ * q (σ x) * g) ≠ 0) →
      IsRegularElliptic x ∧ ∃ y : Kˣ, y ^ n = determinant x) := by
  let := C.topology
  let := C.group
  obtain ⟨⟨w, hl, hu⟩, S, T, hd, hi, hp⟩ := h
  have hs (v : Global.FinitePlace K) :=
    kpTraceTensorFactors.supportAt D hr.ne' v C.levels C.proj hA hf α 1 1
  let Lw := KTheory.placeCompletion K (.inl w)
  have : CharZero Lw := charZero_of_injective_algebraMap (algebraMap K Lw).injective
  constructor
  · rintro x ⟨g, hg⟩
    have he := hl _ ((hs w).1 _ hg)
    change IsRegularElliptic ((E (.inl w) (g.val⁻¹ * AdelicGL.rational K r x * g.val)) ^ n) at he
    have hc : (g.val⁻¹ * AdelicGL.rational K r x * g.val) ^ n =
        g.val⁻¹ * AdelicGL.rational K r (x ^ n) * g.val := by
      rw [map_pow]
      simpa only [inv_inv] using conj_pow (a := g.val⁻¹) (b := AdelicGL.rational K r x) (i := n)
    rw [← map_pow, hc, map_mul, map_mul, map_inv, BaseChange.isRegularElliptic_conj_iff,
      kpAdelicGLEval_rational] at he
    exact TraceFormula.isRegularElliptic_of_map r _ _ he
  · rintro x ⟨g, hg⟩
    have he (v : Global.FinitePlace K) : ∃ z, u (.inl v) z ≠ 0 ∧
        z.right = (E (.inl v) (π g).val)⁻¹ * (B) (.inl v) x * E (.inl v) (π g).val := by
      obtain ⟨z, hz, hne⟩ := (hs v).2 _ hg
      refine ⟨z, hne, ?_⟩
      rw [hz, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, kpSplitCentreQuotientProjection_rational D σ hσ hr.ne',
        map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
      rfl
    constructor
    · obtain ⟨z, hn, hz⟩ := he w
      have hell := hu z hn
      rw [hz, BaseChange.isRegularElliptic_conj_iff] at hell
      exact TraceFormula.isRegularElliptic_of_map r (algebraMap K Lw) x hell
    · apply hd.determinant_pow x
      · intro v hv
        obtain ⟨z, hn, hz⟩ := he v
        exact ⟨E (.inl v) (π g).val, hz ▸ hi v hv z hn⟩
      · intro v hv
        obtain ⟨z, hn, hz⟩ := he v
        obtain ⟨a,ha⟩ := hp v hv z hn
        rw [hz, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at ha
        exact ⟨a,ha⟩

/-- Restricted factors supply compactness, continuity and the exact unramified tail. -/
theorem kpSectionTensorPair_of_factors {f : Tensors} {u : Covers}
    (hf : letI := C.topology; kpTraceTensorFactors D C.ε.val f u) :
    KPSectionTensorPair C f u := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  have h₁ := hf.restrictedLinear D
  have h₂ := hf.restrictedCover D C.levels C.proj
  refine ⟨h₁.cont, h₁.compact, h₂.cont, h₂.compact, hf.2.2.2.1, ?_⟩
  filter_upwards [hf.2.2.1, kpTraceTailUnit_of_genuine D C.ε.val hf.2.2.2.1 hf.2.2.2.2.2.2,
    eventually_adelicTameLinearLevel_eq (K := K) n r] with w hw hu hj
  rw [hj] at hw
  exact ⟨hw,hu⟩

set_option maxHeartbeats 1800000 in
/-- Combine finite support with the matching of the infinite slices to pass
from two operator traces to the input for the tensor comparison. -/
theorem kpSectionTensorTrace_of_support [α.IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K r
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map π = ν → ∀ {f : Tensors} {u : Covers} {l b : ℂ},
      kpTraceTensorFactors D C.ε.val f u → KPSectionTensorSupport C f u →
      KPSectionInfiniteSlices C f u → kpTraceOperatorTrace Δ ν (F f) l →
      kpTraceOperatorTrace Γ μ (U u) b → KPSectionTensorTrace C hr ν α f u l b := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
  intro _ _ _ _ μ _ _ ν _ _ hm f u l b hf hs hinf hl hb
  obtain ⟨ht, hlc, hsc, hc⟩ := kpTrace_adelic_topology K r
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  obtain ⟨hscM, hlcM⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  have htens := kpSectionTensorPair_of_factors C hf
  obtain ⟨hfc, hlk, huc, huk, ha, _⟩ := htens
  obtain ⟨hF, hFK⟩ := kpTraceNormalizedSplit_test (kpTraceNormSplit hr.ne').symm α 1 hfc hlk
  obtain ⟨hU, hUK⟩ := kpTraceNormalizedSplit_test
    (kpTraceCoverSplit D C.levels C.proj hr.ne' hA) α 1 huc huk
  obtain ⟨h₁, h₂⟩ := hs.rational C hr α hf
  exact ⟨kpSectionTensorPair_of_factors C hf, hinf, kpSectionOperatorExpansion C hr hm hl hb
    hF hFK hU hUK (kpTraceCoverSplit_antiGenuine D C.levels C.proj hr.ne' hA α C.ε 1 ha) h₁ h₂⟩

end Langlands.KazhdanPatterson

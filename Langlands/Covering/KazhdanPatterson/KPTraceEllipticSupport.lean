import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
import Langlands.Covering.KazhdanPatterson.KPTraceOperatorComparison
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticCut
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData

/-! # Local support for the central test operators -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory BaseChange JacquetLanglands TraceFormula Global KTheory
open NormalizedTwoCocycle.Extension (inl)
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r

section SupportLemmas
variable {G : Type*} [Group G] {v : FinitePlace K}
variable {p : G →* ↥(AdelicGL.determinantNormOne K r)}
set_option quotPrecheck false
local notation "F" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion

/-- The nonzero set of the input test projects at `v` into the regular elliptic locus. -/
def kpTraceEllipticAt (v : FinitePlace K) (p : G →* H) (f : G → ℂ) : Prop :=
  ∀ x, f x ≠ 0 → IsRegularElliptic (kpTracePlaceProjection v r (p x))

/-- A central average with any weight retains elliptic support because each
central multiplier projects to a scalar at the chosen place. -/
theorem kpTraceEllipticAt.average [MeasurableSpace (Subgroup.center G)]
    {f : G → ℂ} (h : kpTraceEllipticAt v p f) (hr : r ≠ 0) (hp : Function.Surjective p)
    (μ : Measure (Subgroup.center G)) (w : Subgroup.center G → ℂ) :
    kpTraceEllipticAt v p (fun x => ∫ z, w z * f (z.val * x) ∂μ) := by
  let e := (kpTracePlaceProjection v r).toMonoidHom.comp p
  have he : Function.Surjective e := fun a => by
    obtain ⟨x, hx⟩ := hp (kpTracePlaceInclusion v hr a)
    exact ⟨x, (congrArg (kpTracePlaceProjection v r) hx).trans (kpTracePlaceProjection_inclusion v hr a)⟩
  intro x hx
  by_contra hn
  apply hx
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)) (by simp : (∫ _ : Subgroup.center G, (0 : ℂ) ∂μ) = 0)
  intro z
  apply mul_eq_zero_of_right
  by_contra hz
  have hz' : e z.val ∈ Subgroup.center (GeneralLinear r F) := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨b, rfl⟩ := he a
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property b]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
  obtain ⟨a, ha⟩ := hz'
  have hel : IsRegularElliptic (e (z.val * x)) := h _ hz
  rw [map_mul, ← ha, kpTrace_elliptic_scalar_iff] at hel
  exact hn hel

variable [TopologicalSpace G] [MeasurableSpace G] {Γ : Subgroup G}
variable {s : KPTraceCentralTest Γ}

theorem kpTraceEllipticAt.cut (h : kpTraceEllipticAt v p s.f) (hr : r ≠ 0)
    (hp : Function.Surjective p) : kpTraceEllipticAt v p s.cut := by
  have he : s.cut = fun x => ∫ z, (s.w z * (s.ω z : ℂ)) * s.f (z.val * x) ∂s.μ := by
    funext x
    apply integral_congr_ae
    filter_upwards with z
    exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
  rw [he]
  exact h.average hr hp _ _

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem kpTraceEllipticAt.rational {f : G → ℂ} (h : kpTraceEllipticAt v p f)
    (σ : RationalGL K r →* G) (hσ : ∀ x, (p (σ x)).val = AdelicGL.rational K r x) :
    kpTraceRationalSupport σ f := by
  rintro x ⟨g, hg⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hel := h _ hg
  simp only [map_mul, map_inv, BaseChange.isRegularElliptic_conj_iff] at hel
  change IsRegularElliptic (kpAdelicGLEval r (.inl v) (p (σ x)).val) at hel
  rw [hσ, kpAdelicGLEval_rational] at hel
  exact TraceFormula.isRegularElliptic_of_map r _ x hel
end SupportLemmas
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

set_option maxHeartbeats 1500000 in
/-- Local elliptic support on the two original tests gives the rational support needed
for operator comparison after the central cut. -/
theorem kpTraceMatchedTests.operatorComparison_of_ellipticAt (hr : 0 < r) (v : FinitePlace K)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K r
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {l b : ℂ},
      kpTraceEllipticAt v (MonoidHom.id H) s.f →
      kpTraceEllipticAt v (kpSplitCentreQuotientProjection D hr.ne') t.f →
      kpTraceOperatorTrace Δ ν s.cut l → kpTraceOperatorTrace Γ μ t.cut b →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      kpTraceMatchedTests C hr.ne' s.full t.full → b = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
  intro _ _ _ _ μ _ _ ν _ _ hm s t l b hs ht hl hb ha hf
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
  refine kpTraceMatchedTests.operatorComparison C hr hm s t ⟨?_, hl⟩ ⟨?_, hb⟩ ha hf
  · exact (hs.cut hr.ne' Function.surjective_id).rational R (fun _ => rfl)
  · exact (ht.cut hr.ne' hq.surjective).rational _ (kpSplitCentreQuotientProjection_rational D σ hσ hr.ne')

end Langlands.KazhdanPatterson

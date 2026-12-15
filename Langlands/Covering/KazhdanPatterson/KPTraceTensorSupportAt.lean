import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticSupport

/-! # Finite place support of split averages of restricted tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula KTheory NumberField IsDedekindDomain
open kpTraceCentreCoordinates GlobalClassFieldTheory.Reciprocity JacquetLanglands BaseChange
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

private theorem split_nonzero {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P]
    [TopologicalSpace P] [MeasurableSpace P] [Group M] [TopologicalSpace M]
    (e : Y ≃ₜ* P × M) (α : Measure P) (c : ℂ) (k : Y → ℂ) (x : M)
    (h : kpTraceNormalizedSplit e α c k x ≠ 0) : ∃ y, (e y).2 = x ∧ k y ≠ 0 := by
  unfold kpTraceNormalizedSplit kpTraceSplitAverage at h
  obtain ⟨p,hp⟩ := exists_ne_zero_of_integral_ne_zero h
  exact ⟨e.symm (p,x),by rw [e.apply_symm_apply],right_ne_zero_of_mul hp⟩

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
variable {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hr : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
local notation "w₀" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "B" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "π" => kpSplitCentreQuotientProjection D hr
local notation "E" => kpAdelicGLEval r w₀

/-- The nonzero sets of the global functions project into the corresponding
finite nonzero sets, allowing every sheet on the covering side. -/
def kpTraceTensorSupportAt (f : (L) w₀ → ℂ) (u : B w₀ → ℂ) (F : H → ℂ) (U : M → ℂ) : Prop :=
  (∀ x : H, F x ≠ 0 → f (E x.val) ≠ 0) ∧
  (∀ x : M, U x ≠ 0 → ∃ y : B w₀, y.right = E (π x).val ∧ u y ≠ 0)

omit [Finite A] in
theorem kpTraceTensorSupportAt.elliptic {f : (L) w₀ → ℂ} {u : B w₀ → ℂ} {F : H → ℂ} {U : M → ℂ}
    (h : kpTraceTensorSupportAt D hr v f u F U)
    (hf : ∀ x, f x ≠ 0 → IsRegularElliptic x)
    (hu : ∀ y, u y ≠ 0 → IsRegularElliptic y.right) :
    kpTraceEllipticAt v (MonoidHom.id H) F ∧ kpTraceEllipticAt v π U := by
  refine ⟨fun x hx => hf _ (h.1 x hx),?_⟩
  intro x hx
  obtain ⟨y,hy,hne⟩ := h.2 x hx
  change IsRegularElliptic (E (π x).val)
  rw [← hy]
  exact hu y hne

variable [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set (D.localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle w)))
  (hA : ∀ a : A, a ^ n = 1)
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

theorem kpTraceTensorFactors.supportAt {ε : A →* ℂˣ} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : kpTraceTensorFactors D ε f u) (α : Measure ℝ≥0ˣ) (b t : ℂ) :
    kpTraceTensorSupportAt D hr v (f w₀) (u w₀) (kpTraceAdelicLinearTest hr n α b f)
      (kpTraceAdelicCoverTest D hOpen hπ hr hA α t u) := by
  constructor
  · intro x hx
    obtain ⟨y,rfl,hy⟩ := split_nonzero (kpTraceNormSplit hr).symm α b (linearTensor Q f) x hx
    obtain ⟨z,rfl⟩ := kpNumberFieldAdelicProjection_surjective D y
    change f w₀ (E (π (q z)).val) ≠ 0
    rw [kpSplitCentreQuotientProjection_eval_finite]
    rw [kpNumberFieldAdelicProjection_apply, linearTensor_apply] at hy
    intro hz
    apply hy
    refine finprod_eq_zero _ w₀ hz ?_
    apply eventually_cofinite.mp
    filter_upwards [h.2.2.1,z.right.eventually] with w hw hw'
    exact (hw _).trans (ite_eq_left hw')
  · intro x hx
    obtain ⟨y,rfl,hy⟩ := split_nonzero d α t (D.restrictedTensor u) x hx
    obtain ⟨z,rfl⟩ := D.coverMap_surjective y
    rw [kpTraceCoverSplit_apply]
    refine ⟨z w₀,?_,?_⟩
    · change _ = E (π (q (D.coverMap z))).val
      rw [kpSplitCentreQuotientProjection_eval_finite]
      rfl
    · have hu := h.2.2.2.1
      rw [hu.restrictedTensor_coverMap] at hy
      exact fun hz => hy (finprod_eq_zero _ w₀ hz (hu.hasFiniteMulSupport z))

end Langlands.KazhdanPatterson

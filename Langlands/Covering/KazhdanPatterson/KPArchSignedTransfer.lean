import Langlands.Covering.KazhdanPatterson.KPArchLiftCancellation

/-! # The joint archimedean transfer of a signed pair -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open scoped Classical
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField Global
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => kpPureArchimedeanSubgroup C.datum

variable (P C he) in
/-- A family of matching operators whose member at the distinguished place also
matches the triangular integrals. -/
structure SignedTransferData where
  D : TriangleMatching P C he
  T : ∀ v : I, MatchingOperator v C he
  compat : T P.place = D.op

variable (P C he) in
theorem nonempty_signedTransferData : Nonempty (SignedTransferData P C he) := by
  obtain ⟨D⟩ := nonempty_triangleMatching P C he
  let T := fun v : I => Classical.choice (nonempty_matchingOperator v C he)
  exact ⟨D, Function.update T P.place D.op, Function.update_self ..⟩

variable (d : SignedTransferData P C he)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (s : KPSplitPair K)

theorem signedJointSource_coordinates (g : InfiniteAdelicGL K 2) :
    signedJointSource P μ s (jointCoordinates K g) = (fullAverage (signedKernel P μ s)).val.val g := by
  rw [signedJointSource, (jointCoordinates K).symm_apply_apply]

namespace SignedTransferData

/-- The anti-genuine test on the pure infinite subgroup, for a signed pair with
common complementary factor. -/
def kernel : G → ℂ := jointTransfer d.T (signedJointSource P μ s)

theorem regularity :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous (d.kernel μ s) ∧ HasCompactSupport (d.kernel μ s) := by
  have hf := signedJointSource_spherical P μ s
  exact ⟨continuous_jointTransfer d.T hf.1, hasCompactSupport_jointTransfer d.T hf.2.1⟩

theorem integrable :
    letI := C.topology
    letI := C.datum.adelicTopology
    ∀ [MeasurableSpace G] [BorelSpace G] (η : Measure G) [η.IsHaarMeasure],
      Integrable (d.kernel μ s) η := by
  have hf := signedJointSource_spherical P μ s
  let := C.topology
  let := C.datum.adelicTopology
  intro _ _ η _
  exact integrable_jointTransfer d.T hf.1 hf.2.1 η

theorem coefficient (u : rootsOfUnity n K) (g h : G)
    (hu : h.val = inl C.datum.cocycle u * g.val) :
    d.kernel μ s h = (C.ε.val⁻¹ u : ℂ) * d.kernel μ s g :=
  jointTransfer_coefficient d.T _ u g h hu

variable (x : GeneralLinear 2 K)
local notation "B" => fun v : I => baseChange K (placeCompletion K (.inr v)) 2 x
local notation "Q" => fun v : I => LeftQuotient (glCentralizer ((B) v))

theorem orbital (hx : IsRegularSemisimple (x ^ n))
    (η : ∀ v : I, Measure ((Q) v)) (hr : ∀ v, (η v).Regular)
    (hi : ∀ v g, MeasurePreserving (rightTranslate _ g) (η v) (η v)) :
    let a := kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx)
    let F := fun q : ∀ v : I, (Q) v => signedJointSource P μ s fun v => linearOrbit x v (q v)
    let U := fun q => d.kernel μ s (jointStarOrbit C x a q)
    kpTraceStarFamily C x a ∧ Integrable F (Measure.pi η) ∧ Integrable U (Measure.pi η) ∧
      (∏ v : I, (kpTracePlaceWeyl x (.inr v) : ℂ)) * (∫ q, F q ∂Measure.pi η) =
      (∏ v : I, (kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ)) * ∫ q, U q ∂Measure.pi η :=
  jointTransfer_orbital x d.T (signedJointSource_spherical P μ s) hx η hr hi

private local instance ms : MeasurableSpace 𝕜 := borel _

theorem cancel (ν : Measure 𝕜) [ν.IsAddHaarMeasure]
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    {γ : 𝕜 → G} {a : 𝕜ˣ} (hγ : IsLiftedTriangle P C (a ^ n) (a ^ n) γ) :
    Integrable (fun z => d.kernel μ s (γ z)) ν ∧ (∫ z, d.kernel μ s (γ z) ∂ν) = 0 :=
  hγ.signed_cancel d.D d.T ν μ d.compat s h

end SignedTransferData
end Langlands.KazhdanPatterson.KPArchRadial

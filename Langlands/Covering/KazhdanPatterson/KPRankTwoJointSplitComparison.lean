import Langlands.Covering.KazhdanPatterson.KPRankTwoJointPowerOrbit
import Langlands.Covering.KazhdanPatterson.KPJointSplitOrbit

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open GeneralLinear (scalar)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "B" => (∀ v : I, (L) (.inr v))
local notation "b" => fun w => baseChange K (KTheory.placeCompletion K w) 2

/-- The family representing the rational power lift, chosen from the trace signs
independently of the test functions. -/
def powerOrbitFamily (C : KPTraceCoverData hζ 2 0) (he : Even n) (x : X)
    (hx : IsRegularSemisimple (x ^ n)) : C.datum.RestrictedLocalCovers :=
  (kpRankTwoTraceSigns_starFamily C he x hx (kpTrace_ne_zero_of_regular_even he x hx)).choose

theorem powerOrbitFamily_apply (C : KPTraceCoverData hζ 2 0) (he : Even n) (x : X)
    (hx : IsRegularSemisimple (x ^ n)) (v : KTheory.NumberFieldPlace K) :
    powerOrbitFamily C he x hx v = kpTraceStarCoordinate C x v
      (kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx) v) :=
  (kpRankTwoTraceSigns_starFamily C he x hx (kpTrace_ne_zero_of_regular_even he x hx)).choose_spec.2.1 v

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]

/-- The averaged source itself occurs in the two local archimedean factors. -/
abbrev SplitPowerComparison (T : ∀ v : I, MatchingOperator v C he) (a : B → ℂ)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (F : H → ℂ) (U : M → ℂ) (x : X) (hx : IsRegularSemisimple (x ^ n))
    (S : Finset (FinitePlace K)) : Prop :=
  letI := C.topology
  letI := C.group
  JointPowerComparison D σ hσ hr C.levels C.proj S x hx (kpTrace_good_power C hx)
    (powerOrbitFamily C he x hx) (kpJointSplitSource α a)
    (jointTransfer T (kpJointSplitSource α a) ∘ kpArchAssembly D) f u F U

/-- Matching on the two archimedean orbits can be proved with the scalar average
restricted to a compact set, without changing either orbital function. -/
theorem splitPowerComparison_of_pair {T : ∀ v : I, MatchingOperator v C he}
    {a : B → ℂ} {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S → SplitPowerComparison α T a f u F U x hx S := by
  let := C.topology
  let := C.group
  obtain ⟨ha,hf,rfl,rfl⟩ := h
  let z := powerOrbitFamily C he x hx
  have hz := (kpRankTwoTraceSigns_starFamily C he x hx (kpTrace_ne_zero_of_regular_even he x hx)).choose_spec
  refine jointPowerComparison_of_factored D σ hσ hr C.levels C.proj (fun t => Subtype.ext t.property)
    (kpRegular_of_regular_pow hx) hx (kpTrace_good_power C hx) z hz.1 (hf.pair T (kpJointSplitSource α a)) ?_
    (fun v => kpTraceFiniteMatch.to_place C v (hf.1 v) hx (hz.2.2 v))
  intro ν hν hi
  let X₀ : B := fun v => (b) (.inr v) x
  let Y₀ : B := fun v => (z (.inr v)).right
  obtain ⟨S,hS,hX,hY⟩ := compact_restriction α ha.2.1 hT X₀ Y₀
  have ho := (jointTransfer_orbital x T (ha.compactAverage α hS) hx ν hν hi).2.2.2
  refine Eq.trans ?_ (ho.trans ?_)
  · refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards with t
    let g : B := fun v => Quotient.out (t v)
    have hl : (fun v => linearOrbit x v (t v)) = g⁻¹ * X₀ * g := by
      funext v
      exact (congrArg (linearOrbit x v) (Quotient.out_eq (t v))).symm
    change kpJointSplitSource α a (fun v => linearOrbit x v (t v)) =
      kpJointSplitSource (α.restrict S) a (fun v => linearOrbit x v (t v))
    rw [hl, hX]
  · refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards with t
    let g : B := fun v => Quotient.out (t v)
    let y := fun v : I => kpJointConjugate ((D).localCocycle (.inr v)) ((b) (.inr v) x)
      (z (.inr v)) (t v)
    have hy : jointStarOrbit C x (kpRankTwoTraceSigns he x (kpTrace_ne_zero_of_regular_even he x hx)) t =
        kpArchAssembly D y := by
      apply congrArg (kpArchAssembly D)
      funext v
      dsimp only [y,z]
      rw [starOrbit_out, powerOrbitFamily_apply]
      rfl
    change _ = jointTransfer T (kpJointSplitSource α a) (kpArchAssembly D y)
    rw [hy, jointTransfer_assembly, jointTransfer_assembly]
    exact congrArg (_ * ·) (hY g)

end Langlands.KazhdanPatterson.RankTwoMoments

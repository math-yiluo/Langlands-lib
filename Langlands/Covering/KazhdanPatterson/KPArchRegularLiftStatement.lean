import Langlands.Covering.KazhdanPatterson.KPArchJointMatch
import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers
import Langlands.Global.ArchimedeanConvolution

/-! # A corrected power pullback for joint covering tests at infinity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField TraceFormula QuotientIntegration _root_.MeasureTheory
open GlobalClassFieldTheory.Reciprocity LocalClassField
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real _root_.Topology
attribute [local instance] trivialCoefficientAction
open private signEquiv twoRoots from Langlands.Covering.KazhdanPatterson.KPTraceQuadraticProduct

section Coordinates

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)

local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K 2
local notation "Γ" => kpPureArchimedeanSubgroup C.datum

/-- The sign at an infinite place, extended by one at trace zero. -/
def kpArchRootSign (n : ℕ) (v : I) (g : (L) v) : rootsOfUnity n K :=
  if he : Even n then
    if ht : g.val.trace ≠ 0 then
      kpSignRootOfUnity he ((signEquiv K).symm (placeSteinbergSymbol (twoRoots K) (.inr v)
        (-g.det) (Units.mk0 g.val.trace ht)))
    else 1
  else 1

/-- Apply the trace sign to the canonical power lift before assembly. -/
def kpArchCorrectedPower (g : G) : Γ :=
  kpArchAssembly C.datum fun v =>
    let σ := C.datum.localCocycle (.inr v)
    let y := infiniteCoordinates K 2 g v
    inl σ (kpArchRootSign n v y) * kpNthPowerLift σ n y

/-- Absolute Weyl factor in all infinite coordinates. -/
def kpArchRootWeyl (g : G) : ℂ :=
  ∏ v : I, (√(‖(weylDiscriminant (infiniteCoordinates K 2 g v) : v.Completion)‖ ^ v.mult) : ℂ)

/-- The ordinary test value obtained by the pointwise Weyl ratio. -/
def kpArchRegularPullback (b : Γ → ℂ) (g : G) : ℂ :=
  kpArchRootWeyl (g ^ n) / kpArchRootWeyl g * b (kpArchCorrectedPower C g)

end Coordinates

/-- Joint transfer on the regular locus. The orbital identity holds without
spherical invariance. Local smooth representatives give an ordinary smooth
compact kernel when the projected support is everywhere regular. -/
def KPArchRegularLiftStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  let Γ := kpPureArchimedeanSubgroup C.datum
  let e := infiniteCoordinates K 2
  let p := kpPureArchimedeanProjection C.datum
  ∀ b : Γ → ℂ, Continuous b → HasCompactSupport b →
  let f := kpArchRegularPullback C b
  (∀ g, p (kpArchCorrectedPower C g) = g ^ n) ∧
  ((∀ y ∈ tsupport b, ∀ v, IsRegularSemisimple (e (p y) v)) →
    HasCompactSupport f ∧
    ((∀ g, g ^ n ∈ p '' tsupport b → ∃ u : SmoothFunctions K 2, f =ᶠ[𝓝 g] u.val) →
      ∃ u : SmoothCompactKernel K 2, u.val.val = f)) ∧
  ∀ x : GeneralLinear 2 K, IsRegularSemisimple (x ^ n) →
    ∃ a, kpTraceStarFamily C x a ∧
    let Q := ∀ v : NumberField.InfinitePlace K,
      LeftQuotient (glCentralizer (baseChange K (placeCompletion K (.inr v)) 2 x))
    let F := fun q : Q => f (e.symm fun v => linearOrbit x v (q v))
    let U := fun q : Q => b (jointStarOrbit C x a q)
    let w := fun y : GeneralLinear 2 K => ∏ v : NumberField.InfinitePlace K, (kpTracePlaceWeyl y (.inr v) : ℂ)
    (∀ q, w x * F q = w (x ^ n) * U q) ∧
    ∀ [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsFiniteMeasureOnCompacts μ],
      Integrable F μ ∧ Integrable U μ ∧
      w x * (∫ q, F q ∂μ) = w (x ^ n) * ∫ q, U q ∂μ

end Langlands.KazhdanPatterson

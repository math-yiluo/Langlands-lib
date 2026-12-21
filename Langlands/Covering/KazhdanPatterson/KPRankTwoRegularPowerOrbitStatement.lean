import Langlands.Covering.KazhdanPatterson.KPArchRegularLiftStatement
import Langlands.Covering.KazhdanPatterson.KPJointSplitAverage
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointPowerOrbit
import Langlands.Covering.KazhdanPatterson.KPArchFiniteSupport
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison

/-! # Split orbital comparison for a regular pullback and finite matching data -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction

/-- Factorization on norm-one representatives and comparison on the power
orbits for the normalized averages of a pair of full adelic kernels. -/
def KPRankTwoRegularPowerOrbitStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let hr := (by decide : (2 : ℕ) ≠ 0)
  let d := kpTraceCoverSplit C.datum C.levels C.proj hr (fun b => Subtype.ext b.property)
  ∀ z : ℝ≥0ˣ →* Γ, Continuous z →
    (∀ t v, (z t).val.right (.inr v) = splitScalar v t) → (∀ t, d (z t).val = (t,1)) →
  ∀ [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ),
    kpJointFiniteData C f u →
  ∀ (b : Γ → ℂ) (k : C.datum.cocycle.Extension → ℂ),
    (∀ (g : Γ) (y : kpFiniteAdelicCover C.datum),
      k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ u y) →
  let a := kpArchRegularPullback C b ∘ (infiniteCoordinates K 2).symm
  let F := kpTraceNormalizedSplit (kpTraceNormSplit hr).symm α 1 (kpJointFullLinearTest a f)
  let U := kpTraceNormalizedSplit d α (n : ℂ) k
  let A := kpJointSplitSource α a
  let B := fun y => ∫ t, b (z (t ^ n) * kpArchAssembly C.datum y) ∂α
  kpJointFactoredPair C.datum hr C.ε.val A B f u F U ∧
  ∀ x : GeneralLinear 2 K, ∀ hx : IsRegularSemisimple (x ^ n),
    ∃ s, ∃ hs : kpTraceStarFamily C x s, ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S →
      JointPowerComparison C.datum C.rationalLift
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor)
        hr C.levels C.proj S x hx (kpTrace_good_power C hx) hs.choose A B f u F U

end Langlands.KazhdanPatterson

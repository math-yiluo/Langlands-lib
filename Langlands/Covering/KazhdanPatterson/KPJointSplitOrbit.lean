import Langlands.Covering.KazhdanPatterson.KPJointSplitRestriction
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointOrbit

/-! # Regular orbital comparison after split integration -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson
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
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "B" => (∀ v : I, (L) (.inr v))
local notation "d" => kpTraceCoverSplit D C.levels C.proj hr (fun b => Subtype.ext b.property)

variable (C) in
/-- Infinite tuple of the projection of the norm-one representative of a cover class. -/
def kpJointCoverTuple : M →* B := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let e : (D).cocycle.Extension →* B :=
    { toFun := fun g v => g.right (.inr v)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact e.comp ((d).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr ℝ≥0ˣ M))

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] {α : Measure ℝ≥0ˣ} [IsLocallyFiniteMeasure α]

/-- On any two fixed classes the tests agree with a pair from a compact spherical source. -/
theorem kpJointSplitPair.restrict_classes {T : ∀ v : I, MatchingOperator v C he}
    {a : B → ℂ} {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (x : H) (y : M) :
    ∃ a' F' U', kpRankTwoJointPair T a' f u F' U' ∧
      (∀ g : H, F' (g⁻¹ * x * g) = F (g⁻¹ * x * g)) ∧
      (∀ g : M, U' (g⁻¹ * y * g) = U (g⁻¹ * y * g)) := by
  obtain ⟨ha,hf,rfl,rfl⟩ := h
  let l : H →* B := MonoidHom.pi (fun v : I => (kpAdelicGLEval 2 (.inr v)).comp (H).subtype)
  let m := kpJointCoverTuple C
  obtain ⟨S,hS,hX,hY⟩ := compact_restriction α ha.2.1 hT (l x) (m y)
  let a' := kpJointSplitSource (α.restrict S) a
  refine ⟨a',_,_,⟨ha.compactAverage α hS,hf.1,hf.pair T a'⟩,?_,?_⟩
  · intro g
    refine congrArg (fun z : ℂ => z * _) ?_
    change a' (l (g⁻¹ * x * g)) = kpJointSplitSource α a (l (g⁻¹ * x * g))
    rw [map_mul, map_mul, map_inv]
    exact hX (l g)
  · intro g
    refine congrArg (fun z : ℂ => _ * z) ?_
    change a' (fun v => (T v).point (m (g⁻¹ * y * g) v)) =
      kpJointSplitSource α a (fun v => (T v).point (m (g⁻¹ * y * g) v))
    simp only [map_mul, map_inv]
    exact hY (m g)

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
private theorem twisted_eq {A : Type} [Group A] (x : A) {f u : A → ℂ}
    (h : ∀ g : A, f (g⁻¹ * x * g) = u (g⁻¹ * x * g)) :
    twistedOrbitFunction (MonoidHom.id _) x f = twistedOrbitFunction (MonoidHom.id _) x u := by
  funext t
  induction t using Quotient.inductionOn with
  | h g => exact h g

variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)] [SecondCountableTopology (AdelicGL K 2)]
    [T2Space (AdelicGL.determinantNormOne K 2)] [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μ : Measure (AdelicGL.determinantNormOne K 2)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- Projected regular power orbits match for the normalized split pair. -/
theorem kpJointSplitPair.orbit {T : ∀ v : I, MatchingOperator v C he}
    {a : (∀ v : I, (L) (.inr v)) → ℂ}
    {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    letI := C.topology
    letI := C.group
    ∃ hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)),
      ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ,
        (∫ t, kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx hg U t ∂b.orbital) =
          ∫ t, twistedOrbitFunction (MonoidHom.id _) (R x) F t ∂b.orbital := by
  let := C.topology
  let := C.group
  obtain ⟨a',F',U',h',hF,hU⟩ := h.restrict_classes hT (R x) (q (σ (scalar 1 * x ^ n)))
  obtain ⟨hg,ho⟩ := h'.orbit (μ := μ) x hx
  refine ⟨hg,fun b => ?_⟩
  have ho' := ho b
  unfold kpTraceProjectedOrbit at ho' ⊢
  rw [twisted_eq _ hU, twisted_eq _ hF] at ho'
  exact ho'

end Langlands.KazhdanPatterson

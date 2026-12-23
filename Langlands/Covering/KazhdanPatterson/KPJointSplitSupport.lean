import Langlands.Covering.KazhdanPatterson.KPJointLinearEvaluation
import Langlands.Covering.KazhdanPatterson.KPJointSliceVanish
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDiagonalMeasures
import Langlands.Covering.KazhdanPatterson.KPRankTwoRemainderClasses
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Orbit weights for distinct rational eigenvalues with equal powers -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial GeneralLinearGroupPoints Filter
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped Classical CompactlySupported NNReal Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) 2
local notation "hr₂" => (by decide : (2 : ℕ) ≠ 0)
local notation "Q" => fun x => LeftQuotient (twistedCentralizer (MonoidHom.id _) (R x))
local notation "O" => fun x F => twistedOrbitFunction (MonoidHom.id _) (R x) F
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K

/-- Unweighted vanishing and vanishing under every single-place weight outside `v`. -/
structure OrbitVanishesAway (v : I) (x : X) (F : H → ℂ) (η : Measure ((Q) x)) : Prop where
  ordinary : (∫ q, (O) x F q ∂η) = 0
  weighted : ∀ w : V, w ≠ .inr v → ∀ (W : (Q) x → ℝ) (l : OrbitCoordinate x w → ℝ),
    OrbitWeightAt hr₂ x w W l → (∫ q, (W q : ℂ) * (O) x F q ∂η) = 0

variable {n : ℕ} [NeZero n] {𝕜 : Type} [RCLike 𝕜] (p : ArchimedeanPlaceModel K 𝕜)

theorem equalModulus_of_split_collision (s : RegularSplitPair K) (hs : ¬ Function.Injective (s.val ^ n)) :
    HasEqualModulusSplit (modelIso p ((B) (.inr p.place) (δ s.val))) := by
  have he : s.val 0 ^ n = s.val 1 ^ n := by
    by_contra h
    apply hs
    intro i j hij
    simp only [Pi.pow_apply] at hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h hij).elim
    · exact (h hij.symm).elim
    · rfl
  let i := algebraMap K (KTheory.placeCompletion K (.inr p.place))
  let j := p.ringEquiv.toRingHom.comp i
  let u := Units.map j.toMonoidHom
  refine ⟨1, u (s.val 0), u (s.val 1), ?_, ?_, ?_⟩
  · rw [inv_one, one_mul, mul_one, modelIso_apply]
    apply Units.ext
    change (((δ s.val).val.map i).map p.ringEquiv.toRingHom) = _
    rw [diagonalMatrixUnits_val, triangle_val]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.map_apply, u, j]
    all_goals rfl
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (s.property (Units.ext (j.injective (congrArg Units.val h))))
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne n)).mp
    rw [← norm_pow, ← norm_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← map_pow, ← map_pow, he]

private local instance : SecondCountableTopology G := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace G := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space G := (kpTrace_adelic_topology K 2).1
private local instance : T2Space H := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace H := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μ : Measure (AdelicGL.determinantNormOne K 2)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : AdelicGL.determinantNormOne K 2 → ℂ}

theorem orbitVanishesAway_of_slice {x : X} (hx : IsRegularSemisimple x)
    (m : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ)
    {a : (∀ v : I, (L) (.inr v)) → ℂ} (hf : kpJointFiniteData C f u)
    (hF : F = kpJointLinearTest a f) {v : I}
    (hz : VanishesOnArchOrbit x a) (hs : VanishesOnArchSlice x v a) :
    OrbitVanishesAway v x F m.orbital := by
  have he := eventually_linearOrbitFactors hf hF hx
  obtain ⟨S,hS⟩ := he.exists
  obtain ⟨e⟩ := nonempty_orbitEvaluationData S hx m
  refine ⟨hS.integral_zero e hz,?_⟩
  rintro (w | w) hw W l hl
  · obtain ⟨T,hT,hmem⟩ := (he.and (eventually_finset_mem_atTop w)).exists
    obtain ⟨e'⟩ := nonempty_orbitEvaluationData T hx m
    exact hT.integral_finite_zero e' hz ⟨w,hmem⟩ (l := l) hl
  · refine hS.integral_infinite_zero e w (l := l) hl ?_
    exact hs.integral_other e.ν (fun j => (e.infinite j).1) (e.infinite v).2
      (w := w) (fun h => hw (congrArg Sum.inr h)) (fun q => (l q : ℂ))

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (t : KPSplitPair K)
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]
    {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}

theorem orbitVanishesAway_split_collision
    (h : let a := t.tests K (factors p)
         placeMass p θ (unitaryLaw p) a.1 + t.coeff * placeMass p θ (unitaryLaw p) a.2 = 0)
    (hT : ∀ v, MatchesSplitScalar (T v)) (hf : kpJointFiniteData C f u)
    (hF : F = kpJointLinearTest (kpJointSplitSource α (signedJointSource p θ t)) f)
    (m : CommonCentralizerMeasures Δ (ordinaryDiagonal K) μ) (s : RegularSplitPair K)
    (hs : ¬ Function.Injective (s.val ^ n)) :
    OrbitVanishesAway p.place (δ s.val) F (splitDiagonalMeasures K m s).orbital := by
  have hx := (isRegularClass_mk (δ s.val)).mp (isRegularClass_split s)
  have hp := equalModulus_of_split_collision p s hs
  exact orbitVanishesAway_of_slice hx (splitDiagonalMeasures K m s) hf hF
    (signed_vanishes_splitSource p θ t h α hx hp hT) (signed_vanishes_slice α p θ t h hx hp hT)

end Langlands.KazhdanPatterson.RankTwoMoments

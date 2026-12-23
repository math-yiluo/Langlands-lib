import Langlands.Covering.KazhdanPatterson.KPJointArchVanish
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointHeightDifference

/-! # Ordinary orbit evaluation without a regularity assumption on powers -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial Filter
open scoped Classical
open private normalize_conj from Langlands.Covering.KazhdanPatterson.KPTraceRestrictedOrbit
open private tail_finite from Langlands.Covering.KazhdanPatterson.KPJointRestrictedOrbit
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) 2
local notation "E" => kpAdelicGLEval 2
local notation "hr₂" => (by decide : (2 : ℕ) ≠ 0)
local notation "Q" => fun x => LeftQuotient (twistedCentralizer (MonoidHom.id _) (R x))
local notation "Arch" => (∀ v : I, (L) (.inr v))
local notation "FinTest" => (∀ v : FinitePlace K, (L) (.inl v) → ℂ)
local notation "O" => fun x F => twistedOrbitFunction (MonoidHom.id _) (R x) F

/-- Ordinary orbit factorization at the selected places, including the Weyl support. -/
structure LinearOrbitFactors (S : Finset (FinitePlace K)) (x : X) (F : H → ℂ) (a : Arch → ℂ)
    (f : FinTest) : Prop where
  regular : IsRegularSemisimple x
  support : kpTraceWeylSupport x regular ⊆ S
  factors : JointOrbitFactors S hr₂ x (fun q => a fun v => linearOrbit x v (q v))
    (fun v => twistedOrbitFunction (MonoidHom.id _) ((B) (.inl v) x) (f v)) ((O) x F)

theorem eventually_linearOrbitFactors {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
    {c : ℤ} {C : KPTraceCoverData hζ 2 c} {f : FinTest}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    (hf : kpJointFiniteData C f u) {a : Arch → ℂ} {F : H → ℂ} (hF : F = kpJointLinearTest a f)
    {x : X} (hx : IsRegularSemisimple x) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, LinearOrbitFactors S x F a f := by
  obtain ⟨S₁,h₁⟩ := kpTraceUnitDet_exists (R x).val
  filter_upwards [eventually_finset_atTop_subset (eventually_cofinite.mp hf.2.2).toFinset,
    eventually_finset_atTop_subset S₁, eventually_finset_atTop_subset (kpTraceWeylSupport x hx)]
    with S hs₀ hs₁ hs
  refine ⟨hx, hs, ?_⟩
  intro g
  have hd := h₁ S hs₁
  have htail (v : FinitePlace K) (hv : v ∉ S) :=
    of_not_not (fun hn => hv (hs₀ ((eventually_cofinite.mp hf.2.2).mem_toFinset.mpr hn)))
  let w := g⁻¹ * (R x).val * g
  have hw : w ∈ H := Subgroup.Normal.conj_mem' (inferInstance : (H).Normal) _ (R x).property g
  let y : H := ⟨w,hw⟩
  have he : (kpTraceNormSplit hr₂).symm w = (1,y) := by
    rw [← show kpTraceNormSplit hr₂ (1,y) = w from kpTraceNormSplit_one _ y,
      ContinuousMulEquiv.symm_apply_apply]
  have heval (v : KTheory.NumberFieldPlace K) : E v y.val = (E v g)⁻¹ * (B) v x * E v g := by
    change E v (g⁻¹ * AdelicGL.rational K 2 x * g) = _
    rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
    rfl
  dsimp only
  rw [twistedOrbitFunction_mk, MonoidHom.id_apply, ← normalize_conj, he, hF, kpJointLinearTest]
  change a (fun v => E (.inr v) y.val) * (∏ᶠ v, f v (E (.inl v) y.val)) = _
  rw [tail_finite S y.val _ (fun v hv => (htail v hv).1 _
    (hd.conj g _ (fun h => hv (Finset.inl_mem_disjSum.mp h)))), ← mul_assoc]
  simp only [heval]
  rfl

namespace LinearOrbitFactors
variable {S : Finset (FinitePlace K)} {x : RationalGL K 2} {F : AdelicGL.determinantNormOne K 2 → ℂ}
  {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
  {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
  {η : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (kpTraceNormOneEmbedding K 2 x)))}
  (h : LinearOrbitFactors S x F a f) (e : OrbitEvaluationData S x η)
include h e

omit h in
private theorem infinite_zero (hz : VanishesOnArchOrbit x a) :
    infiniteOrbitFactor x e.ν (fun q => a fun v => linearOrbit x v (q v)) = 0 := by
  exact mul_eq_zero_of_right _ (hz e.ν (fun v => (e.infinite v).1) (fun v => (e.infinite v).2))

theorem integral_zero (hz : VanishesOnArchOrbit x a) : (∫ q, (O) x F q ∂η) = 0 := by
  rw [e.eval x h.regular h.support _ _ _ h.factors, infinite_zero e hz, zero_mul, zero_mul]

theorem integral_finite_zero (hz : VanishesOnArchOrbit x a) (v : S) {W : (Q) x → ℝ}
    {l : OrbitCoordinate x (.inl v.val) → ℝ} (hw : OrbitWeightAt hr₂ x (.inl v.val) W l) :
    (∫ q, (W q : ℂ) * (O) x F q ∂η) = 0 := by
  rw [e.eval.mul_finite h.regular h.support h.factors v hw, infinite_zero e hz, zero_mul, zero_mul]

theorem integral_infinite_zero (v : I) {W : (Q) x → ℝ} {l : OrbitCoordinate x (.inr v) → ℝ}
    (hw : OrbitWeightAt hr₂ x (.inr v) W l)
    (hz : (∫ q, (l (q v) : ℂ) * a (fun w => linearOrbit x w (q w)) ∂Measure.pi e.ν) = 0) :
    (∫ q, (W q : ℂ) * (O) x F q ∂η) = 0 := by
  rw [e.eval.mul_infinite h.regular h.support h.factors v hw, infiniteOrbitFactor, hz, mul_zero,
    zero_mul, zero_mul]

end LinearOrbitFactors
end Langlands.KazhdanPatterson.RankTwoMoments

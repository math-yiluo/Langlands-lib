import Langlands.Covering.KazhdanPatterson.KPArchTriangleMatching
import Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

/-! # Archimedean substitution under the determinant-norm section -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Classical NNReal Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands KTheory NumberField Global Function
open NormalizedTwoCocycle.Extension (sectionMap)
open private scalarSection positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "E" => fun v : I => (C.datum.localCocycle (.inr v)).Extension
local notation "root" => positiveUnitRoot (Module.finrank ℚ K * 2)

/-- The infinite coordinate of the scalar section with determinant norm `t`. -/
def splitScalar (v : I) (t : ℝ≥0ˣ) : (L) v :=
  kpAdelicGLEval 2 (.inr v) (scalarSection t)

omit [NumberField K] in
private theorem realEmbedding_model (x : ℝ) :
    P.ringEquiv (PositiveRealIdeles.realEmbedding K P.place x) = (x : 𝕜) := by
  cases P with
  | @ofIsReal v hv =>
    simp only [ArchimedeanPlaceModel.place, PositiveRealIdeles.realEmbedding, dite_eq_left hv]
    exact (InfinitePlace.Completion.ringEquivRealOfIsReal hv).apply_symm_apply x
  | @ofIsComplex v hv =>
    simp only [ArchimedeanPlaceModel.place, PositiveRealIdeles.realEmbedding,
      dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hv)]
    exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).apply_symm_apply (x : ℂ)

/-- Logarithmic size of the central factor at each infinite place. -/
def splitShift (K : Type) [Field K] [NumberField K] (t : ℝ≥0ˣ) : ℝ :=
  Real.log (((positiveUnitRoot (Module.finrank ℚ K * 2)) t : ℝ≥0) : ℝ)

omit [NeZero n] in
private theorem shift_pow (t : ℝ≥0ˣ) : splitShift K (t ^ n) = n * splitShift K t := by
  rw [splitShift, splitShift, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow]

theorem modelIso_splitScalar (t : ℝ≥0ˣ) (g : (L) P.place) :
    modelIso P (splitScalar P.place t * g) = dilate (splitShift K t) (modelIso P g) := by
  let a := PositiveRealIdeles.full K ((root) t)
  rw [map_mul, modelIso_apply]
  change Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom
    (Matrix.GeneralLinearGroup.map (kpAdeleEval (.inr P.place))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) * modelIso P g = _
  erw [Matrix.GeneralLinearGroup.map_scalar, Matrix.GeneralLinearGroup.map_scalar]
  apply Units.ext
  change Matrix.scalar (Fin 2) (P.ringEquiv (PositiveRealIdeles.realEmbedding K P.place
    (((root) t : ℝ≥0) : ℝ))) * (modelIso P g).val = Real.exp (splitShift K t) • (modelIso P g).val
  rw [splitShift, Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((root) t).ne_zero)), realEmbedding_model,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

/-- Compatibility with the actual scalar section and finiteness of local weights
above its orbits, expressed without choosing a model of the completion. -/
def MatchesSplitScalar {v : I} (T : MatchingOperator v C he) : Prop :=
  (∀ (t : ℝ≥0ˣ) (g : (L) v),
    T.point (splitScalar v (t ^ n) * g) = splitScalar v t * T.point g) ∧
  ∀ g : (L) v, {w : ℂ | ∃ y : (E) v, ∃ t : ℝ≥0ˣ,
    y.right = splitScalar v t * g ∧ T.weight y = w}.Finite

theorem MatchesDilation.splitScalar {T : MatchingOperator P.place C he}
    (h : MatchesDilation P T) : MatchesSplitScalar T := by
  constructor
  · intro t g
    let s := sectionMap (C.datum.localCocycle (.inr P.place))
    apply (modelIso P).injective
    rw [modelIso_splitScalar]
    apply h.1 (s (KPArchRadial.splitScalar P.place (t ^ n) * g)) (s g) (splitShift K t)
    exact (modelIso_splitScalar (P := P) (t ^ n) g).trans (by rw [shift_pow]; rfl)
  · intro g
    apply (h.2 (modelIso P g)).subset
    rintro _ ⟨y,t,hy,rfl⟩
    exact ⟨y, splitShift K t, by change modelIso P y.right = _; rw [hy, modelIso_splitScalar], rfl⟩

end Langlands.KazhdanPatterson.KPArchRadial

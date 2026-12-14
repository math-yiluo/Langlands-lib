import Langlands.Covering.KazhdanPatterson.KPTraceProductAverage
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCenter
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace

/-! # The exceptional orbital integrals of a global linear central average -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global TraceFormula Automorphic BaseChange JacquetLanglands GeneralLinear
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity MeasureTheory
open AdelicBlockDeterminantCharacter
open scoped NNReal Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
open private insertPlace eval_insertPlace from Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
open private normalize positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (v : HeightOneSpectrum (𝓞 K))
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Z" => Subgroup.center H
local notation "R" => kpTraceNormOneEmbedding K r
local notation "Δ" => adelicDeterminantNormOneRational K r
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "L" => GeneralLinear r F
local notation "B" => (kpTracePlaceProjection v r).toMonoidHom.ker

/-- The finite scalar coordinate in the center of the determinant norm-one group. -/
def kpTracePlaceScalar (hr : 0 < r) : Fˣ →* Z :=
  (kpTraceProductCenter (kpTracePlaceSplit v hr.ne') (scalarCenterContinuousEquiv hr)).toMonoidHom.comp
    (MonoidHom.inl _ _)

private theorem insertPlace_scalar (a : Fˣ) :
    insertPlace v r (scalar a) = AdelicGL.scalar K r (kpPlaceIdeleInclusion (.inl v) a) := by
  apply kpAdelicGL_ext
  intro w
  rw [eval_insertPlace]
  let b := kpPlaceIdeleInclusion (.inl v) a
  change _ = Matrix.GeneralLinearGroup.map (kpAdeleEval w) (Matrix.GeneralLinearGroup.scalar (Fin r) b)
  rw [Matrix.GeneralLinearGroup.map_scalar]
  by_cases hw : w = .inl v
  · subst w
    erw [Pi.mulSingle_eq_same]
    have he : Units.map (kpAdeleEval (.inl v)).toMonoidHom b = a :=
      Units.ext (kpAdeleEval_kpPlaceIdeleInclusion_self (.inl v) a)
    exact congrArg (Matrix.GeneralLinearGroup.scalar (Fin r)) he.symm
  · have he : Units.map (kpAdeleEval w).toMonoidHom b = 1 :=
      Units.ext (kpAdeleEval_kpPlaceIdeleInclusion_of_ne hw a)
    erw [Pi.mulSingle_eq_of_ne hw, he, map_one]

theorem kpTracePlaceScalar_val (hr : 0 < r) (a : Fˣ) :
    (kpTracePlaceScalar v hr a).val = kpTraceNormalizedScalar K hr.ne' (kpPlaceIdeleInclusion (.inl v) a) := by
  change kpTracePlaceInclusion v hr.ne' (scalar a) * 1 = _
  rw [mul_one]
  exact congrArg (normalize (K := K) hr.ne') (insertPlace_scalar v a)

theorem kpTraceLinearCharacter_place (hr : 0 < r) (χ : Ideles K →* ℂˣ)
    (hχ : ∀ t : ℝ≥0ˣ, χ (PositiveRealIdeles.full K t) = 1) (a : Fˣ) :
    kpTraceLinearCharacter hr χ (kpTracePlaceScalar v hr a) = χ (kpPlaceIdeleInclusion (.inl v) a) := by
  let b := kpPlaceIdeleInclusion (.inl v) a
  let t := positiveUnitRoot (Module.finrank ℚ K * r) (determinantNorm K r (AdelicGL.scalar K r b))
  have he : AdelicGL.scalar K r ((PositiveRealIdeles.full K t)⁻¹ * b) =
      (kpTracePlaceScalar v hr a).val.val := by
    rw [map_mul, map_inv, kpTracePlaceScalar_val]
    rfl
  rw [kpTraceLinearCharacter_apply hr χ _ he, map_mul, map_inv, hχ, inv_one, one_mul]

set_option maxHeartbeats 800000 in
theorem kpTraceLinearCharacter_local [CompactSpace (AdeleQuotient K)]
    {S : CuspidalOperatorRealization K r} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
    (hχ : S.HasCentralCharacter χ) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (e : FiniteCompletion K v ≃+* F) (he : Continuous e.symm)
    (heK : ∀ x : K, e (algebraMap K (FiniteCompletion K v) x) = algebraMap K F x)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear (r + 1) F) W} {ω : Fˣ →* ℂˣ}
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (hω : Classification.HasScalarCharacter τ scalar ω) (a : Fˣ) :
    kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
      (kpTracePlaceScalar v (Nat.succ_pos r) a) = ω a := by
  rw [kpTraceLinearCharacter_place v _ _ (centralIdeleCharacter_positive_of_splitCentre hχ hS),
    eq_kpTraceLocalCharacter hχ v e ht hω]
  exact congrArg (centralIdeleCharacter K χ) (finiteIdeleInclusion_of_completion_equiv v e he heK a).symm

set_option maxHeartbeats 800000 in
/-- The linear exceptional term vanishes after global central averaging for a
product test with the specified local factor and central character. -/
theorem kpTrace_exceptional_orbit {n : ℕ} (hr : 0 < r)
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (ν : Measure Fˣ) [ν.IsHaarMeasure]
    (m : Measure Z) [m.IsHaarMeasure] (χ : Z →* ℂˣ) (ω : Fˣ →* ℂˣ)
    (he : ∀ a, χ (kpTracePlaceScalar v hr a) = ω a)
    {φ : L → ℂ} (hz : kpTraceExceptionalZero K n (glCentralAverage ν ω φ))
    {f : H → ℂ} (u : B → ℂ) (hf : ∀ a b, f (kpTracePlaceSplit v hr.ne' (a,b)) = φ a * u b)
    (x : RationalGL K r) (hx : IsRegularElliptic x) (hpow : ¬ IsRegularElliptic (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    orbitalIntegral (R x) b.orbital (centerAverage m χ f) = 0 := by
  have := LocalFieldTopology.t2Space F
  have hB : IsClosed (B : Set H) := isClosed_singleton.preimage (kpTracePlaceProjection v r).continuous
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set H)
  obtain ⟨U, hU⟩ := kpTrace_gl_product_average (kpTracePlaceSplit v hr.ne') hr m ν χ ω he u
  exact kpTracePlaceSplit_exceptional v hr.ne' hz
    (fun y _ _ => kpTracePlaceFactor.of_product _ _ U (hU f φ hf)) x hx hpow b

end Langlands.KazhdanPatterson

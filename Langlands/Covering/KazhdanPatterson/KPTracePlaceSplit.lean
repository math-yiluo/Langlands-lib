import Langlands.Covering.KazhdanPatterson.KPTracePlaceFactor
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Analysis.Local.RestrictedProductModularCharacter
import Langlands.TraceFormula.NormOneFinitePlaceSplit

/-! # Splitting off one finite place in determinant norm one -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity AdelicBlockDeterminantCharacter MeasureTheory
open scoped NNReal Classical
open private normalize scalarSection scalarSection_commute positiveUnitRoot continuous_normalize
  from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private Langlands.RestrictedProductMeasure.continuous_mulSingle
  from Langlands.Analysis.Local.RestrictedProductModularCharacter
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (v : HeightOneSpectrum (𝓞 K))
local notation "H" => AdelicGL.determinantNormOne K r
local notation "V" => KTheory.NumberFieldPlace K
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "L" => GeneralLinear r F
local notation "Ψ" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
local notation "U" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces 1) r
local notation "E" => kpAdelicGLEval r (.inl v)

/-- Evaluation of a determinant norm-one matrix at a finite place. -/
def kpTracePlaceProjection (r : ℕ) : AdelicGL.determinantNormOne K r →ₜ* GeneralLinear r F where
  toMonoidHom := (kpAdelicGLEval r (.inl v)).comp (AdelicGL.determinantNormOne K r).subtype
  continuous_toFun := by
    have he : Continuous (kpAdelicGLEval r (.inl v)) := by
      have hc := (RestrictedProduct.continuous_eval (Sum.inl v)).comp
        (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm.continuous
      exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g
    exact he.comp continuous_subtype_val

private def insertPlace (r : ℕ) : GeneralLinear r F →ₜ* AdelicGL K r :=
  let e := kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
  let U₀ := adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces 1) r
  ⟨e.toMonoidHom.comp (RestrictedProduct.mulSingleMonoidHom U₀ (.inl v)),
    e.continuous.comp (Langlands.RestrictedProductMeasure.continuous_mulSingle U₀ (.inl v))⟩

private theorem eval_insertPlace (w : V) (x : L) :
    kpAdelicGLEval r w (insertPlace v r x) =
      Pi.mulSingle (M := fun j => GeneralLinear r (KTheory.placeCompletion K j)) (.inl v) x w := by
  change kpAdelicGLEval r w (Ψ (RestrictedProduct.mulSingle U (.inl v) x)) = _
  rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  rfl

/-- Insert the finite coordinate and remove its positive real split component. -/
def kpTracePlaceInclusion (hr : r ≠ 0) : L →ₜ* H :=
  ⟨(normalize (K := K) hr).comp (insertPlace v r).toMonoidHom,
    (continuous_normalize hr).comp (insertPlace v r).continuous⟩

private theorem eval_scalarSection (t : ℝ≥0ˣ) : E (scalarSection t) = 1 := by
  let a := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * r) t)
  change Matrix.GeneralLinearGroup.map (kpAdeleEval (.inl v))
    (Matrix.GeneralLinearGroup.scalar (Fin r) a) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar]
  have ha : Units.map (kpAdeleEval (.inl v)).toMonoidHom a = 1 := by
    apply Units.ext
    change (finitePlaceCompletionRingEquiv v).symm (a.val.2 v) = 1
    rw [show a.val.2 v = 1 from rfl, map_one]
  exact (congrArg (Matrix.GeneralLinearGroup.scalar (Fin r)) ha).trans (map_one _)

local notation "P" => kpTracePlaceProjection v r
local notation "B" => (kpTracePlaceProjection v r).toMonoidHom.ker

theorem kpTracePlaceProjection_inclusion (hr : r ≠ 0) (x : L) :
    P (kpTracePlaceInclusion v hr x) = x := by
  change E ((scalarSection (determinantNorm K r (insertPlace v r x)))⁻¹ * insertPlace v r x) = x
  erw [map_mul, map_inv, eval_scalarSection, inv_one, one_mul, eval_insertPlace, Pi.mulSingle_eq_same]

private theorem inclusion_commute (hr : r ≠ 0) (x : L) (y : B) :
    Commute (kpTracePlaceInclusion v hr x) (y : H) := by
  have he : E y.val.val = 1 := y.property
  have hc : Commute (insertPlace v r x) y.val.val := by
    apply kpAdelicGL_ext
    intro w
    rw [map_mul, map_mul, eval_insertPlace]
    by_cases hw : w = .inl v
    · subst w; rw [he, mul_one, one_mul]
    · erw [Pi.mulSingle_eq_of_ne hw, one_mul, mul_one]
  exact Subtype.ext (((scalarSection_commute (determinantNorm K r (insertPlace v r x))
    y.val.val).inv_left.mul_left hc).eq)

/-- The remaining group is the kernel of evaluation at the chosen place. -/
def kpTracePlaceSplit (hr : r ≠ 0) : L × B ≃ₜ* H :=
  splitProjectionMulHomeomorph P (kpTracePlaceInclusion v hr)
    (kpTracePlaceProjection_inclusion v hr) (inclusion_commute v hr)

theorem kpTracePlaceSplit_rational (hr : r ≠ 0) (x : RationalGL K r) :
    ((kpTracePlaceSplit v hr).symm (kpTraceNormOneEmbedding K r x)).1 = baseChange K F r x :=
  kpAdelicGLEval_rational r (.inl v) x

local notation "R" => kpTraceNormOneEmbedding K r
local notation "Δ" => adelicDeterminantNormOneRational K r

/-- A vanishing local factor at one finite place suffices for the linear
vanishing hypothesis of the finite comparison. -/
theorem kpTracePlaceSplit_exceptional {n : ℕ} (hr : r ≠ 0)
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {φ : L → ℂ} (hz : kpTraceExceptionalZero K n φ) {f : H → ℂ}
    (hf : ∀ x : RationalGL K r, IsRegularElliptic x → ¬ IsRegularElliptic (x ^ n) →
      kpTracePlaceFactor (kpTracePlaceSplit v hr) (R x) f φ)
    (x : RationalGL K r) (hx : IsRegularElliptic x) (hpow : ¬ IsRegularElliptic (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    orbitalIntegral (R x) b.orbital f = 0 := by
  have := LocalFieldTopology.t2Space F
  have hB : IsClosed (B : Set H) := isClosed_singleton.preimage (P).continuous
  have := hB.locallyCompactSpace
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set H)
  exact hz.global (kpTracePlaceSplit v hr) (kpTracePlaceSplit_rational v hr) hf x hx hpow b

end Langlands.KazhdanPatterson

import Langlands.Automorphic.CuspidalHilbertAdelicCompletion
import Langlands.Automorphic.RealizationSummandClassMap

/-! # The band completion and the positive-quotient class map -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ComplexInnerProductSpace

namespace Langlands.Automorphic.RealizationSummand

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme GroupSchemeFunctions OperatorDeterminantSlice

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

local notation "n" => (r + 1)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

local instance bandCompletionAffine : IsAffine (GLG).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance bandCompletionSmooth : Smooth (GLG).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance bandCompletionRationalAddCommGroup :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance bandCompletionContinuousAddCommGroup :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance bandCompletionFiniteSmoothAddCommGroup :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance bandCompletionAutomorphicAddCommGroup :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance bandCompletionStableAddCommGroup :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance bandCompletionRealizationAddCommGroup (R : CuspidalOperatorRealization F r) :
    AddCommGroup R.Space := Submodule.addCommGroup _

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (i : T.toGrp ⟶ GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
  (R : CuspidalOperatorRealization F r) (hdesc : HasPositiveDescent F r T i R)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [hHaar : (Measure.haar : Measure (normOneSubgroup F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).IsMulRightInvariant]
  (hPD : ParabolicDynamicStatement.{0})

local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "Q" => PositiveRationalQuotient F GLG T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F GLG T i
local notation "μB" => CuspidalHilbertOrbitCoefficient.bandMeasure F r
local notation "pQ" => RealizationSummand.projection F n T i
local notation "S" => fullAEL2CuspidalSubmodule F GLG hPD hG T i hi I e hc
local notation "πQ" => fullAEL2CuspidalBoundedRightAction F GLG hPD hG T i hi I e hc
local notation "aGL" => GeneralLinearGroupPoints.adelicHomeomorph F n
local notation "Φ" => classMap F r T i R hdesc hi I e hc hPD
local notation "cB" => bandConstant F n T i hi I e hc
local notation "hct" => bandConstant_ne_top_of_descent F r T i R hdesc hi I e hc
local notation "Lw" => bandPullback F r T i hi I e hc hPD hct

include R hdesc hi e hc hHaar hPD in
set_option maxHeartbeats 800000 in
/-- The class of a source form pulls back to its band class. -/
theorem bandPullback_classMap (f : R.Space) :
    bandPullback F r T i hi I e hc hPD
      (bandConstant_ne_top_of_descent F r T i R hdesc hi I e hc)
      (classMap F r T i R hdesc hi I e hc hPD f) =
        translatedToL2 R.realization R.cuspidal 1 f := by
  have hq : QuasiMeasurePreserving pQ μB μQ := by
    refine ⟨measurable_projection F n T i, ?_⟩
    rw [CuspidalHilbertOrbitCoefficient.bandMeasure, map_bandMeasure F n T i hi I e hc]
    exact Measure.smul_absolutelyContinuous
  have hpull : ((Lw (Φ f) : Lp ℂ 2 μB) : _ → ℂ) =ᵐ[μB] ((Φ f).val : Q → ℂ) ∘ pQ :=
    MemLp.coeFn_toLp _
  apply Lp.ext
  refine hpull.trans ((hq.ae_eq_comp (coeFn_classMap F r T i R hdesc hi I e hc hPD f)).trans ?_)
  refine Filter.EventuallyEq.trans (ae_of_all _ fun q => ?_)
    (memLp_translate_of_cuspidal R.realization R.cuspidal 1 f).coeFn_toLp.symm
  change descended F r T i R hdesc f (pQ q) =
    toQuotient F n R.realization f (translate F n 1 q)
  rw [translate_one, toQuotient_eq_descended F r T i R hdesc]

variable (b : R.realization.UnitaryForm) (hb : ComputesBandInnerProduct R.realization b)

local notation "bandScale" => Real.sqrt (ENNReal.toReal cB)

include hdesc hHaar in
private theorem bandScale_ne_zero : (bandScale : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (ENNReal.toReal_pos
      (bandConstant_ne_zero F n T i hi I e hc (Nat.succ_ne_zero r)) hct)).ne'

include hb in
set_option maxHeartbeats 800000 in
private theorem scaled_classMap_inner (f g : R.Space) :
    ⟪((bandScale : ℂ) • Φ) f, ((bandScale : ℂ) • Φ) g⟫ = b.inner f g := by
  have h := inner_bandPullback_translated F r T i R hdesc hi I e hc hPD hct (Φ f) 1 g
  simp only [bandPullback_classMap F r T i R hdesc hi I e hc hPD f, map_one,
    one_apply_eq_self] at h
  calc
    _ = (cB).toReal • ⟪Φ f, Φ g⟫ := by
      simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg, Complex.real_smul]
    _ = _ := h.symm
    _ = _ := (inner_translatedToL2 R.realization R.cuspidal 1 f g).trans
      (by simpa only [translate_one] using (hb f g).symm)

/-- The class map scaled by the square root of the band measure ratio extends isometrically. -/
def completionEmbedding : b.HilbertCompletion →ₗᵢ[ℂ] S :=
  b.finiteForm.hilbertEmbeddingOfInner ((bandScale : ℂ) • Φ)
    (scaled_classMap_inner F r T i R hdesc hi I e hc hPD b hb)

local notation "J" => completionEmbedding F r T i R hdesc hi I e hc hPD b hb

@[simp]
theorem completionEmbedding_toHilbert (f : R.Space) :
    J (b.finiteForm.toHilbert f) = (bandScale : ℂ) • Φ f :=
  InvariantPositiveForm.hilbertEmbeddingOfInner_toHilbert b.finiteForm _ _ f

set_option maxHeartbeats 800000 in
/-- The image of the completion is the closure of the unscaled class map. -/
theorem range_completionEmbedding : Set.range J = closure (Set.range Φ) := by
  unfold completionEmbedding
  rw [InvariantPositiveForm.range_hilbertEmbeddingOfInner b.finiteForm]
  apply congrArg closure
  ext x
  have hscale := bandScale_ne_zero F r T i R hdesc hi I e hc
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(bandScale : ℂ) • f, (Φ).map_smul _ _⟩
  · rintro ⟨f, rfl⟩
    refine ⟨(bandScale : ℂ)⁻¹ • f, ?_⟩
    simp only [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hscale, one_smul]

variable (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ)
  (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1) (hRχ : R.realization.HasCentralCharacter χ)

local notation "B" => translatedHilbertEmbedding R.realization R.cuspidal (Nat.succ_ne_zero r)
  χ hχ hRχ b hb
local notation "U" => OperatorUnitaryFormCore.AdelicCompletion.action (adelicCompletion R χ hχ hRχ b hb)

private theorem sqrt_mul_inner_sqrt_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ENNReal) (w y : H) :
    (Real.sqrt c.toReal : ℂ) * ⟪w, (Real.sqrt c.toReal : ℂ) • y⟫ =
      c.toReal • ⟪w, y⟫ := by
  simp only [inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ENNReal.toReal_nonneg, Complex.real_smul]

set_option maxHeartbeats 300000 in
private theorem inner_bandPullback_translatedEmbedding (w : S) (a : AdelicGL F n) (f : R.Space) :
    ⟪Lw w, B a (b.finiteForm.toHilbert f)⟫ =
      (bandScale : ℂ) * ⟪w, πQ ((aGL).symm a) (J (b.finiteForm.toHilbert f))⟫ := by
  let A := πQ ((aGL).symm a)
  have hB := translatedHilbertEmbedding_toHilbert R.realization R.cuspidal (Nat.succ_ne_zero r)
    χ hχ hRχ b hb a f
  have hJ := completionEmbedding_toHilbert F r T i R hdesc hi I e hc hPD b hb f
  calc
    _ = ⟪Lw w, translatedToL2 R.realization R.cuspidal a f⟫ :=
      congrArg (Inner.inner ℂ (Lw w)) hB
    _ = (cB).toReal • ⟪w, A (Φ f)⟫ :=
      inner_bandPullback_translated F r T i R hdesc hi I e hc hPD hct w a f
    _ = (bandScale : ℂ) * ⟪w, A ((bandScale : ℂ) • Φ f)⟫ := by
      simpa only [map_smul] using (sqrt_mul_inner_sqrt_smul cB w (A (Φ f))).symm
    _ = _ := congrArg (fun y => (bandScale : ℂ) * ⟪w, A y⟫) hJ.symm

set_option maxHeartbeats 300000 in
private theorem inner_bandPullback_completionEmbedding (w : S) (x : b.HilbertCompletion) :
    ⟪Lw w, B 1 x⟫ = (bandScale : ℂ) * ⟪w, J x⟫ := by
  refine b.finiteForm.denseRange_toHilbert.induction_on x ?_ ?_
  · exact isClosed_eq (continuous_const.inner (B 1).continuous)
      (continuous_const.mul (continuous_const.inner (J).continuous))
  · intro f
    simpa only [map_one, one_apply_eq_self] using
      inner_bandPullback_translatedEmbedding F r T i R hdesc hi I e hc hPD b hb χ hχ hRχ w 1 f

set_option maxHeartbeats 300000 in
/-- The extended class map intertwines the reconstructed adelic action and quotient
right translation. -/
theorem completionEmbedding_intertwines (a : AdelicGL F n) (x : b.HilbertCompletion) :
    J (U a x) = πQ ((aGL).symm a) (J x) := by
  refine b.finiteForm.denseRange_toHilbert.induction_on x ?_ ?_
  · exact isClosed_eq ((J).continuous.comp (U a).continuous)
      ((πQ ((aGL).symm a)).continuous.comp (J).continuous)
  · intro f
    apply ext_inner_left ℂ
    intro w
    apply mul_left_cancel₀ (bandScale_ne_zero F r T i R hdesc hi I e hc)
    refine (inner_bandPullback_completionEmbedding F r T i R hdesc hi I e hc hPD b hb χ hχ hRχ
      w _).symm.trans ?_
    have h := (adelicHilbertRepresentation_realizes R cuspidalHilbertOrbitCoefficient
      χ hχ hRχ b hb).1 a (b.finiteForm.toHilbert f)
    exact (congrArg (Inner.inner ℂ (Lw w)) h).trans
      (inner_bandPullback_translatedEmbedding F r T i R hdesc hi I e hc hPD b hb χ hχ hRχ w a f)

end Langlands.Automorphic.RealizationSummand

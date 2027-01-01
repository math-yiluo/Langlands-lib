import Langlands.Covering.KazhdanPatterson.KPTraceComplexCoverPowers

/-! # Joint convolution normalization at one complex place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open Langlands.Analysis Langlands.Hecke Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure KTheory NumberField
open scoped Classical CompactlySupported ComplexConjugate Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

/-- The pullback of the ordinary test and the rescaled covering test have
convolution scales in the fixed ratio `d * n^r`. -/
def PairedLocalStatement {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
    {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
    [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
    (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ]
    [MeasurableSpace (C.datum.localCocycle (.inr v)).Extension]
    (m : Measure (C.datum.localCocycle (.inr v)).Extension) : Prop :=
  letI := C.topology (.inr v)
  letI := C.group (.inr v)
  ∀ [BorelSpace (C.datum.localCocycle (.inr v)).Extension] [IsHaarMeasure m],
    ∃ a : ℝ, ∀ R d : ℝ, 0 < d →
      IsScaledPowerFamily m (fun j x => linearPower hv μ n R j x.right) a ∧
      IsScaledPowerFamily m (fun j x => (d : ℂ) * coverPower hv C μ R j x) (d * n^r * a)

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "E" => (C.datum.localCocycle w).Extension
local notation "P" => project hv C
local notation "χ" => phase hv C

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]

theorem pairedLocal [MeasurableSpace E] (m : Measure E) : PairedLocalStatement hv C μ m := by
  let := C.topology w
  let := C.group w
  intro _ _
  obtain ⟨_,_,_⟩ := cover_topology hv C
  obtain ⟨a,ha,h⟩ := exists_power_scale (P) m μ (project_proper hv C) (project_surjective hv C)
  refine ⟨a, fun R d hd => ⟨?_, ?_⟩⟩
  · let f := radialSource r (NeZero.pos n) R
    have he (g : C_c(G, ℂ)) : twistedPullback (P) 1 g = fun x => g (P x) := by
      funext x
      simp only [twistedPullback, MonoidHom.one_apply, Units.val_one, one_mul]
    have hc : Continuous (twistedPullback (P) 1 f) := by
      rw [he]
      exact f.continuous.comp (project_proper hv C).continuous
    have hs : HasCompactSupport (twistedPullback (P) 1 f) := by
      rw [he]
      exact HasCompactSupport.of_support_subset_isCompact
        ((project_proper hv C).isCompact_preimage f.hasCompactSupport.isCompact)
        (fun _ hg => subset_tsupport _ hg)
    specialize h 1 f hc hs
    rw [he] at hc hs h
    refine ⟨ha,hc,hs,fun x => ?_,fun j => ?_⟩
    · exact linearPower_selfAdjoint hv μ n R x.right
    funext x
    specialize h j x
    rw [he] at h
    exact h
  · rw [show d * (n : ℝ)^r * a = d * (a * n^r) by ac_rfl]
    apply IsScaledPowerFamily.rescale _ hd
    let f := radialTarget r R
    have hc : Continuous (twistedPullback (P) (χ) f) := continuous_coverTest hv C f.continuous
    have hs : HasCompactSupport (twistedPullback (P) (χ) f) := compact_coverTest hv C f.hasCompactSupport
    have he : coverPower hv C μ R 0 = twistedPullback (P) (χ) f := by
      funext x
      exact coverPower_zero hv C μ R x
    have hn0 := NeZero.pos n
    refine ⟨by positivity, he.symm ▸ hc, he.symm ▸ hs, coverPower_selfAdjoint hv C μ R, fun j => ?_⟩
    funext x
    rw [he, h (χ) f hc hs, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_pow, coverPower, coverTest, twistedPullback, inv_pow]
    have hn : ((n : ℂ)^r)^j ≠ 0 := pow_ne_zero j (pow_ne_zero r (Nat.cast_ne_zero.mpr hn0.ne'))
    dsimp only [f]
    field_simp

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace

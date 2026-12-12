import Langlands.Analysis.HaarRestrictionUniqueness
import Langlands.Shimura.Unitary.HarrisBallTrivialization
import Langlands.Shimura.Unitary.HarrisCayleyTranslationJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate

/-! # Haar measure in Harris Cayley coordinates -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.LinearLieGroup
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "point" => harrisCayleyPoint (r + 1) I d
local notation "coord" => harrisCayleyCoord (r + 1) I d
local notation "domain" => harrisCayleyDomain (r + 1) I d
local notation "σ" => harrisArchimedeanInvolution (r + 1) I d

omit [Fintype I] in
private theorem continuous_harrisMatrix : Continuous (v : G → M) :=
  Units.continuous_val.comp continuous_subtype_val

/-- The Cayley chart image consists of group matrices for which adding the identity
gives an invertible matrix. -/
def harrisCayleyTarget : Set G := {g | IsUnit (v g + 1)}

theorem isOpen_harrisCayleyTarget : IsOpen (harrisCayleyTarget (r := r) (I := I) (d := d)) := by
  have hop : IsOpen {m : M | IsUnit m} := Units.isOpen
  exact hop.preimage (continuous_harrisMatrix.add continuous_const)

theorem continuousOn_harrisCayleyPoint : ContinuousOn (point : F → G) domain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hval : Continuous (fun x : domain => v (point x.val)) := by
    refine (analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint.continuousOn.comp_continuous
      continuous_subtype_val (fun x => x.property)).congr ?_
    intro x
    exact (harrisUnitaryMatrix_harrisCayleyPoint x.property).symm
  have hinv (x : domain) : (((point x.val).val⁻¹ : Mˣ) : M) = σ (v (point x.val)) :=
    Units.inv_eq_of_mul_eq_one_right (harrisUnitaryMatrix_mul_involution (point x.val)).1
  apply Continuous.subtype_mk
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  exact (((σ).linear.continuous_of_finiteDimensional).comp hval).congr fun x => (hinv x).symm

theorem continuousOn_harrisCayleyCoord : ContinuousOn (coord : G → F) harrisCayleyTarget := by
  intro g hg
  have hc : ContinuousAt (fun x : G => cayleyInverse (v x)) g :=
    (analyticAt_cayleyInverse (show IsUnit (v g + 1) from hg)).continuousAt.comp
      continuous_harrisMatrix.continuousAt
  have hout := ((harrisLieCoord (r + 1) I d : S →L[ℝ] F).comp
    (subspaceProj S)).continuous.continuousAt.comp hc
  exact hout.continuousWithinAt

theorem harrisCayleyPoint_image_eq {B : Set F} (hB : B ⊆ domain) :
    point '' B = harrisCayleyTarget ∩ coord ⁻¹' B := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one (hB hx), ?_⟩
    change coord (point x) ∈ B
    rwa [harrisCayleyCoord_point (hB hx)]
  · rintro ⟨hg, hcoord⟩
    exact ⟨coord g, hcoord, harrisCayleyPoint_coord hg⟩

private theorem harrisCayleyPoint_injOn : InjOn (point : F → G) domain := by
  intro x hx y hy heq
  have h := congrArg coord heq
  rwa [harrisCayleyCoord_point hx, harrisCayleyCoord_point hy] at h

private theorem harrisCayleyDensity_lintegral_finite_pos {ε : ℝ} (hε : 0 < ε)
    (hclosed : Metric.closedBall (0 : F) ε ⊆ domain) :
    let B := Metric.ball (0 : F) ε
    let w (x : F) := ENNReal.ofReal (harrisCayleyHaarDensity x)
    0 < (∫⁻ x in B, w x) ∧ (∫⁻ x in B, w x) < ∞ := by
  let B := Metric.ball (0 : F) ε
  let w (x : F) := ENNReal.ofReal (harrisCayleyHaarDensity x)
  have hB : B ⊆ domain := Metric.ball_subset_closedBall.trans hclosed
  have hw : Measurable w := measurable_harrisCayleyHaarDensity.ennreal_ofReal
  refine ⟨(lintegral_pos_iff_support hw).mpr ?_, ?_⟩
  · have hs : B ⊆ Function.support w := fun x hx =>
      (ENNReal.ofReal_pos.mpr (harrisCayleyHaarDensity_pos (hB hx))).ne'
    have hvol : 0 < (volume.restrict B) B := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_self]
      exact Metric.measure_ball_pos (volume : Measure F) 0 hε
    exact hvol.trans_le (measure_mono hs)
  · have hcont := continuousOn_harrisCayleyHaarDensity.mono hclosed
    have hcomp := isCompact_closedBall (0 : F) ε
    obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hε.le⟩ hcont
    have hle : (∫⁻ x in B, w x) ≤ ENNReal.ofReal (harrisCayleyHaarDensity x) * volume B := by
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy =>
        ENNReal.ofReal_le_ofReal (hmax (Metric.ball_subset_closedBall hy))
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

/-- On a sufficiently small Cayley ball, Haar measure is a positive finite
multiple of Lebesgue measure with the reciprocal frame determinant density. -/
def HarrisCayleyHaarMeasureStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  ∀ (μ : Measure G), IsHaarMeasure μ →
  ∃ (ε : ℝ) (k : ℝ≥0∞), 0 < ε ∧ 0 < k ∧ k < ∞ ∧ Metric.closedBall (0 : F) ε ⊆ domain ∧
    ∀ f : G → ℝ≥0∞, Measurable f →
      (∫⁻ g in point '' Metric.ball (0 : F) ε, f g ∂μ) =
        k * ∫⁻ x in Metric.ball (0 : F) ε, ENNReal.ofReal (harrisCayleyHaarDensity x) * f (point x)

theorem harrisCayleyHaarMeasure : HarrisCayleyHaarMeasureStatement (r := r) (I := I) (d := d) := by
  intro μ hμ
  let : μ.IsHaarMeasure := hμ
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : μ.IsMulRightInvariant := harrisUnitaryHaarRightInvariant μ
  let : μ.IsInvInvariant := harrisUnitaryHaarInvInvariant μ
  obtain ⟨τ, hτ, hτsub⟩ :=
    Metric.isOpen_iff.mp (isOpen_harrisCayleyDomain (n := r + 1) (I := I) (d := d))
      0 zero_mem_harrisCayleyDomain
  let ε := τ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclosed : Metric.closedBall (0 : F) ε ⊆ domain :=
    (Metric.closedBall_subset_ball (by dsimp [ε]; linarith)).trans hτsub
  let B := Metric.ball (0 : F) ε
  let U := point '' B
  let p : F → G := (domain).piecewise point (fun _ => 1)
  let w (x : F) := ENNReal.ofReal (harrisCayleyHaarDensity x)
  let ν := Measure.map p ((volume.restrict B).withDensity w)
  have hB : B ⊆ domain := Metric.ball_subset_closedBall.trans hclosed
  have hp : Measurable p := continuousOn_harrisCayleyPoint.measurable_piecewise
    continuousOn_const isOpen_harrisCayleyDomain.measurableSet
  have hpB (x : F) (hx : x ∈ B) : p x = point x := piecewise_eq_of_mem _ _ _ (hB hx)
  have hUtarget : U ⊆ harrisCayleyTarget := by
    change point '' B ⊆ _
    rw [harrisCayleyPoint_image_eq hB]
    exact inter_subset_left
  have hUopen : IsOpen U := by
    change IsOpen (point '' B)
    rw [harrisCayleyPoint_image_eq hB]
    exact continuousOn_harrisCayleyCoord.isOpen_inter_preimage isOpen_harrisCayleyTarget Metric.isOpen_ball
  have hU : MeasurableSet U := hUopen.measurableSet
  have hμU : 0 < μ U :=
    hUopen.measure_pos μ ⟨point 0, mem_image_of_mem _ (Metric.mem_ball_self hε)⟩
  have hμtop : μ U < ∞ :=
    (measure_mono (image_mono Metric.ball_subset_closedBall)).trans_lt
      ((isCompact_closedBall (0 : F) ε).image_of_continuousOn
        (continuousOn_harrisCayleyPoint.mono hclosed)).measure_lt_top
  have hνApply {T : Set G} (hT : MeasurableSet T) :
      ν T = ∫⁻ x in B ∩ p ⁻¹' T, w x := by
    rw [Measure.map_apply hp hT, withDensity_apply _ (hp hT), Measure.restrict_restrict (hp hT),
      inter_comm]
  obtain ⟨hpos, htop⟩ := harrisCayleyDensity_lintegral_finite_pos hε hclosed
  have hνuniv : ν univ = ∫⁻ x in B, w x := by rw [hνApply MeasurableSet.univ, preimage_univ, inter_univ]
  have : IsFiniteMeasure ν := ⟨hνuniv ▸ htop⟩
  have hνsupp : ν.restrict U = ν := by
    ext t ht
    have hset : B ∩ p ⁻¹' (t ∩ U) = B ∩ p ⁻¹' t := by
      ext x
      change (x ∈ B ∧ p x ∈ t ∧ p x ∈ U) ↔ x ∈ B ∧ p x ∈ t
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by
        rw [hpB x h.1]
        exact mem_image_of_mem _ h.1⟩⟩
    rw [Measure.restrict_apply ht, hνApply (ht.inter hU), hνApply ht, hset]
  have hνU : 0 < ν U := by
    have heq : ν U = ν univ := by
      conv_rhs => rw [← hνsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [heq, hνuniv]
    exact hpos
  have hloc (g : G) (T : Set G) (hT : MeasurableSet T) (hTU : T ⊆ U) :
      ν (T ∩ (fun x => g⁻¹ * x) ⁻¹' U) = ν (U ∩ (fun y => g * y) ⁻¹' T) := by
    rw [hνApply (hT.inter (hU.preimage (measurable_const_mul _))),
      hνApply (hU.inter (hT.preimage (measurable_const_mul _)))]
    let S₀ := B ∩ p ⁻¹' (U ∩ (fun y => g * y) ⁻¹' T)
    let T₀ := B ∩ p ⁻¹' (T ∩ (fun x => g⁻¹ * x) ⁻¹' U)
    let L := harrisCayleyLeftTransition g
    have hS₀ : MeasurableSet S₀ := Metric.isOpen_ball.measurableSet.inter
      (hp (hU.inter (hT.preimage (measurable_const_mul _))))
    have hdest (x : F) (hx : x ∈ S₀) : g * point x ∈ T := by
      have h := hx.2.2
      change g * p x ∈ T at h
      rwa [hpB x hx.1] at h
    have hunit (x : F) (hx : x ∈ S₀) : IsUnit (v (g * point x) + 1) :=
      hUtarget (hTU (hdest x hx))
    have hpoint (x : F) (hx : x ∈ S₀) : point (L x) = g * point x :=
      harrisCayleyPoint_coord (hunit x hx)
    have himg : L '' S₀ = T₀ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hzEq⟩ := hTU (hdest x hx)
        have hzL : z = L x := by
          change z = coord (g * point x)
          rw [← hzEq, harrisCayleyCoord_point (hB hz)]
        have hy : L x ∈ B := hzL ▸ hz
        refine ⟨hy, ?_⟩
        change p (L x) ∈ T ∧ g⁻¹ * p (L x) ∈ U
        rw [hpB _ hy, hpoint x hx, inv_mul_cancel_left]
        exact ⟨hdest x hx, mem_image_of_mem _ hx.1⟩
      · intro hy
        have hy' := hy.2
        change p y ∈ T ∧ g⁻¹ * p y ∈ U at hy'
        rw [hpB y hy.1] at hy'
        obtain ⟨x, hx, hxEq⟩ := hy'.2
        have hgx : g * point x = point y := by rw [hxEq, mul_inv_cancel_left]
        refine ⟨x, ⟨hx, ?_⟩, ?_⟩
        · change p x ∈ U ∧ g * p x ∈ T
          rw [hpB x hx, hgx]
          exact ⟨mem_image_of_mem _ hx, hy'.1⟩
        · change coord (g * point x) = y
          rw [hgx, harrisCayleyCoord_point (hB hy.1)]
    have hinj : InjOn L S₀ := by
      intro x hx y hy hxy
      apply harrisCayleyPoint_injOn (hB hx.1) (hB hy.1)
      exact mul_left_cancel (by simpa only [hpoint x hx, hpoint y hy] using congrArg point hxy)
    have hder (x : F) (hx : x ∈ S₀) : HasFDerivWithinAt L (fderiv ℝ L x) S₀ x :=
      (harrisCayleyTranslationJacobian g x (hB hx.1) (hunit x hx)).1.hasFDerivAt.hasFDerivWithinAt
    change (∫⁻ x in T₀, w x) = ∫⁻ x in S₀, w x
    rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS₀ hder hinj]
    exact setLIntegral_congr_fun hS₀ fun x hx =>
      (harrisCayleyTranslationJacobian g x (hB hx.1) (hunit x hx)).2
  have hprop := haarRestrictionUniqueness μ ν U hU hμU hμtop hνsupp hloc
  let K := ν U / μ U
  have hK : 0 < K := CanonicallyOrderedAdd.mul_pos.mpr
    ⟨hνU, bot_lt_iff_ne_bot.mpr (ENNReal.inv_ne_zero.mpr hμtop.ne)⟩
  have hKtop : K < ∞ :=
    ENNReal.mul_lt_top (measure_lt_top ν U) (ENNReal.inv_lt_top.mpr hμU)
  refine ⟨ε, K⁻¹, hε, bot_lt_iff_ne_bot.mpr (ENNReal.inv_ne_zero.mpr hKtop.ne),
    ENNReal.inv_lt_top.mpr hK, hclosed, fun f hf => ?_⟩
  have hμeq : μ.restrict U = K⁻¹ • ν := by
    rw [hprop, ← show K = ν U / μ U from rfl, smul_smul,
      ENNReal.inv_mul_cancel hK.ne' hKtop.ne, one_smul]
  change (∫⁻ g, f g ∂μ.restrict U) = _
  rw [hμeq, lintegral_smul_measure, lintegral_map hf hp]
  change K⁻¹ * (∫⁻ x, (f ∘ p) x ∂(volume.restrict B).withDensity w) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_harrisCayleyHaarDensity.ennreal_ofReal
    (hf.comp hp)]
  congr 1
  exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => by
    simp only [Pi.mul_apply, Function.comp_apply, hpB x hx]

end Langlands.Shimura

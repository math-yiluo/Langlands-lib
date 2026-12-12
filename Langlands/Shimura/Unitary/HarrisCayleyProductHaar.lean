import Langlands.Shimura.Unitary.HarrisCayleyHaarMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import Batteries.Tactic.OpenPrivate

/-! # Product Haar measure in translated Harris Cayley charts -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "point" => harrisCayleyPoint (r + 1) I d
local notation "coord" => harrisCayleyCoord (r + 1) I d
local notation "domain" => harrisCayleyDomain (r + 1) I d

/-- The image of the small Cayley chart left translated by `q`. -/
def harrisCayleyTranslatePatch (q : G) (ε : ℝ) : Set G :=
  {y | q⁻¹ * y ∈ point '' Metric.ball (0 : F) ε}

theorem isOpen_harrisCayleyTranslatePatch (q : G) {ε : ℝ}
    (hε : Metric.ball (0 : F) ε ⊆ domain) : IsOpen (harrisCayleyTranslatePatch q ε) := by
  have hop : IsOpen (point '' Metric.ball (0 : F) ε) := by
    rw [harrisCayleyPoint_image_eq hε]
    exact continuousOn_harrisCayleyCoord.isOpen_inter_preimage
      isOpen_harrisCayleyTarget Metric.isOpen_ball
  exact hop.preimage (continuous_const.mul continuous_id)

theorem mem_harrisCayleyTranslatePatch (q : G) {ε : ℝ} (hε : 0 < ε) :
    q ∈ harrisCayleyTranslatePatch q ε := by
  change q⁻¹ * q ∈ point '' Metric.ball (0 : F) ε
  rw [inv_mul_cancel]
  exact ⟨0, Metric.mem_ball_self hε, harrisCayleyPoint_zero⟩

/-- The translated Cayley chart as a homeomorphism of its open source and target. -/
def harrisCayleyTranslateChart (q : G) {ε : ℝ} (hε : Metric.ball (0 : F) ε ⊆ domain) :
    Metric.ball (0 : F) ε ≃ₜ harrisCayleyTranslatePatch q ε where
  toFun x := ⟨q * point x.val, by
    change q⁻¹ * (q * point x.val) ∈ point '' Metric.ball (0 : F) ε
    rw [inv_mul_cancel_left]
    exact mem_image_of_mem point x.property⟩
  invFun y := ⟨coord (q⁻¹ * y.val), by
    obtain ⟨x, hx, heq⟩ := y.property
    rw [← heq, harrisCayleyCoord_point (hε hx)]
    exact hx⟩
  left_inv x := Subtype.ext (by
    change coord (q⁻¹ * (q * point x.val)) = x.val
    rw [inv_mul_cancel_left, harrisCayleyCoord_point (hε x.property)])
  right_inv y := Subtype.ext (by
    obtain ⟨x, hx, heq⟩ := y.property
    change point x = q⁻¹ * y.val at heq
    change q * point (coord (q⁻¹ * y.val)) = y.val
    rw [← heq, harrisCayleyCoord_point (hε hx), heq, mul_inv_cancel_left])
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuousOn_harrisCayleyPoint.comp_continuous
      continuous_subtype_val (fun x => hε x.property))
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuousOn_harrisCayleyCoord.comp_continuous
      (continuous_const.mul continuous_subtype_val) fun y => ?_
    obtain ⟨x, hx, heq⟩ := y.property
    change point x = q⁻¹ * y.val at heq
    rw [← heq]
    exact isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one (hε hx)

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

theorem measurableEmbedding_harrisCayleyTranslateChart (q : G) {ε : ℝ}
    (hε : Metric.ball (0 : F) ε ⊆ domain) :
    MeasurableEmbedding (fun x : Metric.ball (0 : F) ε => q * point x.val) :=
  (MeasurableEmbedding.subtype_coe (isOpen_harrisCayleyTranslatePatch q hε).measurableSet).comp
    (harrisCayleyTranslateChart q hε).toMeasurableEquiv.measurableEmbedding

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]

/-- The same Cayley density holds after left translation and taking the product
with another measure space. -/
def HarrisCayleyProductHaarStatement : Prop :=
  have := ‹SigmaFinite (volume : Measure E)›;
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure →
    ∃ (ε : ℝ) (k : ℝ≥0∞), 0 < ε ∧ 0 < k ∧ k < ∞ ∧ Metric.ball (0 : F) ε ⊆ domain ∧
      ∀ (q : G) (f : G × E → ℝ≥0∞), Measurable f →
        (∫⁻ y in harrisCayleyTranslatePatch q ε ×ˢ (univ : Set E), f y
          ∂μ.prod volume) =
        k * ∫⁻ x in Metric.ball (0 : F) ε ×ˢ (univ : Set E),
          ENNReal.ofReal (harrisCayleyHaarDensity x.1) * f (q * point x.1, x.2)

theorem harrisCayleyProductHaar : HarrisCayleyProductHaarStatement
    (r := r) (I := I) (d := d) (E := E) := by
  intro μ hμ
  classical
  let : μ.IsHaarMeasure := hμ
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  obtain ⟨ε, k, hε, hk, hkfinite, hB, hchart⟩ := harrisCayleyHaarMeasure μ hμ
  let B := Metric.ball (0 : F) ε
  let U := point '' B
  have hB' : B ⊆ domain := Metric.ball_subset_closedBall.trans hB
  refine ⟨ε, k, hε, hk, hkfinite, hB', fun q f hf => ?_⟩
  let m := (MeasurableEquiv.mulLeft q : G ≃ᵐ G)
  let g (y : G) := ∫⁻ z : E, f (y, z)
  have hg : Measurable g := hf.lintegral_prod_right'
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hf.aemeasurable]
  have htrans :
      (∫⁻ y in harrisCayleyTranslatePatch q ε, g y ∂μ) = ∫⁻ y in U, g (q * y) ∂μ := by
    have hpre : m ⁻¹' harrisCayleyTranslatePatch q ε = U := by
      ext y
      change (q⁻¹ * (q * y) ∈ U) ↔ y ∈ U
      rw [inv_mul_cancel_left]
    have h := setLIntegral_map (μ := μ)
      (isOpen_harrisCayleyTranslatePatch q hB').measurableSet hg m.measurable
    rw [show μ.map m = μ from map_mul_left_eq_self μ q, hpre] at h
    exact h
  rw [show (fun y : G => ∫⁻ z : E, f (y, z)) = g from rfl, htrans,
    hchart (fun y => g (q * y)) (hg.comp (measurable_const_mul q))]
  have hpoint : Measurable (B.piecewise point (fun _ => 1) : F → G) :=
    (continuousOn_harrisCayleyPoint.mono hB').measurable_piecewise
      continuous_const.continuousOn Metric.isOpen_ball.measurableSet
  let w (x : F) := ENNReal.ofReal (harrisCayleyHaarDensity x)
  let F' (p : F × E) := w p.1 * f (q * (B.piecewise point (fun _ => 1)) p.1, p.2)
  have hF' : Measurable F' := measurable_harrisCayleyHaarDensity.ennreal_ofReal.comp measurable_fst
    |>.mul (hf.comp (((measurable_const_mul q).comp (hpoint.comp measurable_fst)).prodMk measurable_snd))
  have hF'eq (p : F × E) (hp : p ∈ B ×ˢ (univ : Set E)) :
      F' p = w p.1 * f (q * point p.1, p.2) := by
    simp only [F', piecewise_eq_of_mem B _ _ hp.1]
  change k * (∫⁻ x in B, w x * g (q * point x)) =
    k * (∫⁻ p in B ×ˢ (univ : Set E), w p.1 * f (q * point p.1, p.2))
  congr 1
  rw [← setLIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ) hF'eq]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF'.aemeasurable]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro x hx
  simp only [F', piecewise_eq_of_mem B _ _ hx, g]
  exact (lintegral_const_mul _ (hf.comp (measurable_const.prodMk measurable_id))).symm

end Langlands.Shimura

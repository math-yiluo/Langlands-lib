import Langlands.Analysis.WeightedImageJacobian
import Langlands.Shimura.Unitary.HarrisCayleyProductHaar

/-! # The weighted image inequality in Harris product Cayley charts -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.LinearLieGroup

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]

local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "point" => harrisCayleyPoint (r + 1) I d
local notation "domain" => harrisCayleyDomain (r + 1) I d
local notation "V" => (F × E)
local notation "X" => (G × E)
local notation "B[" ε "]" => Set.prod (Metric.ball (0 : F) ε) (univ : Set E)
local notation "U[" q "," ε "]" => Set.prod (harrisCayleyTranslatePatch q ε) (univ : Set E)

/-- Left-translated Cayley coordinates on the first factor of a product. -/
def harrisProductCayleyPoint (q : G) (x : V) : X := (q * point x.1, x.2)

/-- The Cayley density as a weight on the Euclidean product chart. -/
def harrisProductCayleyDensity (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (harrisCayleyHaarDensity x.1)

local notation "p" => (harrisProductCayleyPoint : G → V → X)
local notation "w" => (harrisProductCayleyDensity : V → ℝ≥0∞)

omit [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)] in
theorem measurable_harrisProductCayleyDensity : Measurable w :=
  measurable_harrisCayleyHaarDensity.ennreal_ofReal.comp measurable_fst

private theorem measurableEmbedding_restricted_prod {A Y Z : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {s : Set A} (f : A → Y) (hf : MeasurableEmbedding (fun x : s => f x.val)) :
    MeasurableEmbedding (fun x : s.prod (univ : Set Z) => (f x.val.1, x.val.2)) := by
  let e := (MeasurableEquiv.Set.prod s (univ : Set Z)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl s) (MeasurableEquiv.Set.univ Z))
  exact (hf.prodMap (MeasurableEquiv.refl Z).measurableEmbedding).comp e.measurableEmbedding

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] in
private theorem productCayley_measurableEmbedding (q : G) {ε : ℝ}
    (hε : Metric.ball (0 : F) ε ⊆ domain) :
    MeasurableEmbedding (fun x : B[ε] => p q x.val) :=
  measurableEmbedding_restricted_prod (fun x => q * point x)
    (measurableEmbedding_harrisCayleyTranslateChart q hε)

omit [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)] in
theorem harrisProductCayleyPoint_image (q : G) {ε : ℝ}
    (hε : Metric.ball (0 : F) ε ⊆ domain) : p q '' B[ε] = U[q, ε] := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(harrisCayleyTranslateChart q hε ⟨x.1, hx.1⟩).property, mem_univ _⟩
  · intro hy
    let x := (harrisCayleyTranslateChart q hε).symm ⟨y.1, hy.1⟩
    refine ⟨(x, y.2), ⟨x.property, mem_univ _⟩, Prod.ext ?_ rfl⟩
    exact congrArg Subtype.val ((harrisCayleyTranslateChart q hε).apply_symm_apply ⟨y.1, hy.1⟩)

omit [BorelSpace E] in
private theorem productCayley_setLIntegral (μ : Measure X) {ε : ℝ} (k : ℝ≥0∞)
    (hε : Metric.ball (0 : F) ε ⊆ domain) (q : G)
    (hchart : ∀ g : X → ℝ≥0∞, Measurable g →
      (∫⁻ y in U[q, ε], g y ∂μ) = k * ∫⁻ x in B[ε], w x * g (p q x))
    (s : Set X) (hs : s ⊆ U[q, ε]) (g : X → ℝ≥0∞) :
    (∫⁻ y in s, g y ∂μ) = k * ∫⁻ x in B[ε] ∩ p q ⁻¹' s, w x * g (p q x) := by
  let b : B[ε] → V := Subtype.val
  let i : B[ε] → X := fun x => p q x.val
  let ρ := (volume : Measure V).withDensity w
  let ν := ρ.comap b
  have hB : MeasurableSet (B[ε]) := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hb : MeasurableEmbedding b := MeasurableEmbedding.subtype_coe hB
  have hi : MeasurableEmbedding i := productCayley_measurableEmbedding q hε
  have hwb : Measurable w := measurable_harrisProductCayleyDensity
  have hwtop (x : V) : w x < ∞ := ENNReal.ofReal_lt_top
  have hmapb : ν.map b = ρ.restrict (B[ε]) := by
    simpa only [b, Subtype.range_coe] using hb.map_comap ρ
  have hfull (g' : X → ℝ≥0∞) :
      (∫⁻ y, g' y ∂ν.map i) = ∫⁻ x in B[ε], w x * g' (p q x) := by
    rw [hi.lintegral_map]
    change (∫⁻ x, (g' ∘ p q) (b x) ∂ν) = _
    rw [← hb.lintegral_map, hmapb]
    dsimp only [ρ]
    rw [restrict_withDensity hB,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hwb (.of_forall hwtop)]
    rfl
  have hμ : μ.restrict (U[q, ε]) = k • ν.map i := Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_smul_measure, hfull, smul_eq_mul, ← hchart f hf]
  rw [← restrict_restrict_of_subset hs, hμ, restrict_smul, hi.restrict_map,
    lintegral_smul_measure, hi.lintegral_map, smul_eq_mul]
  change k * (∫⁻ x, (g ∘ p q) (b x) ∂ν.restrict (b ⁻¹' (p q ⁻¹' s))) = _
  rw [← hb.lintegral_map, ← hb.restrict_map, hmapb,
    restrict_restrict' hB, inter_comm]
  dsimp only [ρ]
  rw [restrict_withDensity', lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hwb (.of_forall hwtop)]
  rfl

/-- A Jacobian bound in product Cayley coordinates bounds the integral on
the image by its weighted source integral with respect to product Haar. -/
def HarrisCayleyImageBoundStatement : Prop :=
  have := ‹IsAddHaarMeasure (volume : Measure E)›;
  have := ‹BorelSpace E›;
  have := ‹FiniteDimensional ℝ E›;
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure →
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : F) ε ⊆ domain ∧
      ∀ (q q' : G) (T : X → X) (s : Set X) (A : V → V) (D : V → V →L[ℝ] V)
        (J : X → ℝ≥0∞),
      MeasurableSet s → s ⊆ U[q, ε] → Measurable A →
      (∀ x ∈ B[ε] ∩ p q ⁻¹' s, A x ∈ B[ε] ∧ p q' (A x) = T (p q x) ∧
        HasFDerivWithinAt A (D x) (B[ε] ∩ p q ⁻¹' s) x ∧
        ENNReal.ofReal |(D x).det| * w (A x) ≤ w x * J (p q x)) →
      ∀ g : X → ℝ≥0∞, Measurable g →
        (∫⁻ y in T '' s, g y ∂μ.prod volume) ≤ ∫⁻ y in s, J y * g (T y) ∂μ.prod volume

set_option maxHeartbeats 700000 in
theorem harrisCayleyImageBound : HarrisCayleyImageBoundStatement
    (r := r) (I := I) (d := d) (E := E) := by
  intro μ hμ
  let : (volume : Measure V).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    constructor
  obtain ⟨ε, k, hε, hk, hkfinite, hB, hchart⟩ := harrisCayleyProductHaar
    (r := r) (I := I) (d := d) (E := E) μ hμ
  refine ⟨ε, hε, hB, fun q q' T s A D J hs hsrc hA hdata g hg => ?_⟩
  classical
  let s' := B[ε] ∩ p q ⁻¹' s
  have hb : MeasurableSet (B[ε]) := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hsrcEmb := productCayley_measurableEmbedding (E := E) q hB
  have htgtEmb := productCayley_measurableEmbedding (E := E) q' hB
  have hs' : MeasurableSet s' := by
    have hm := hsrcEmb.measurable hs
    have he : (Subtype.val : B[ε] → V) '' ((fun x : B[ε] => p q x.val) ⁻¹' s) = s' := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hsY, rfl⟩
        exact ⟨hy, hsY⟩
      · rintro ⟨hx, hsX⟩
        exact ⟨⟨x, hx⟩, hsX, rfl⟩
    rw [← he]
    exact (MeasurableEmbedding.subtype_coe hb).measurableSet_image.2 hm
  have hsrcImage : p q '' s' = s := by
    rw [image_inter_preimage, harrisProductCayleyPoint_image q hB, inter_eq_right.mpr hsrc]
  have htgtImage : p q' '' (A '' s') = T '' s := by
    rw [← hsrcImage, image_image, image_image]
    exact image_congr (fun x hx => (hdata x hx).2.1)
  have hAimage : A '' s' ⊆ B[ε] := image_subset_iff.mpr fun x hx => (hdata x hx).1
  have hTimage : T '' s ⊆ U[q', ε] := by
    rw [← htgtImage, ← harrisProductCayleyPoint_image q' hB]
    exact image_mono hAimage
  have hpre : B[ε] ∩ p q' ⁻¹' (T '' s) = A '' s' := by
    rw [← htgtImage]
    ext x
    constructor
    · rintro ⟨hx, y, hy, heq⟩
      have h := htgtEmb.injective
        (show p q' (⟨y, hAimage hy⟩ : B[ε]).val = p q' (⟨x, hx⟩ : B[ε]).val from heq)
      have heq' : y = x := congrArg Subtype.val h
      rwa [← heq']
    · intro hx
      exact ⟨hAimage hx, mem_image_of_mem _ hx⟩
  rw [productCayley_setLIntegral _ k hB q' (hchart q') _ hTimage g, hpre,
    productCayley_setLIntegral _ k hB q (hchart q) s hsrc (fun y => J y * g (T y))]
  refine mul_le_mul_right ?_ k
  let p' : V → X := (B[ε]).piecewise (p q') (fun _ => (1, 0))
  have hp' : Measurable p' := by
    apply measurable_of_restrict_of_restrict_compl hb
    · change Measurable (fun x : B[ε] => p' x.val)
      rw [show (fun x : B[ε] => p' x.val) = (fun x : B[ε] => p q' x.val) from
        funext fun x => piecewise_eq_of_mem _ _ _ x.property]
      exact htgtEmb.measurable
    · let Bc : Set V := (B[ε])ᶜ
      change Measurable (fun x : Bc => p' x.val)
      rw [show (fun x : Bc => p' x.val) = (fun _ : Bc => ((1, 0) : X)) from
        funext fun x => piecewise_eq_of_notMem _ _ _ x.property]
      exact measurable_const
  let g' (x : V) := w x * g (p' x)
  have hg' : Measurable g' := measurable_harrisProductCayleyDensity.mul (hg.comp hp')
  have huse : (∫⁻ y in A '' s', w y * g (p q' y)) = ∫⁻ y in A '' s', g' y := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAimage (ae_restrict_mem hb)] with y hy
    simp only [g', p', piecewise_eq_of_mem _ _ _ hy]
  rw [huse]
  refine (weightedImageJacobian volume s' A D hs' hA (fun x hx => (hdata x hx).2.2.1)
    g' hg').trans ?_
  apply setLIntegral_mono' hs'
  intro x hx
  obtain ⟨hAx, heq, _, hD⟩ := hdata x hx
  simp only [g', p', piecewise_eq_of_mem _ _ _ hAx, heq, ← mul_assoc]
  exact mul_le_mul_left hD _

end Langlands.Shimura

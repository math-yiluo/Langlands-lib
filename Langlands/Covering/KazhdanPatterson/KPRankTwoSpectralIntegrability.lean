import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedMass
import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedSeries

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments

section
variable {J X Q : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
  [MeasurableSpace X] [MeasurableSpace Q] {σ : Measure X} [SigmaFinite σ]
  {μ : Measure Q} [IsFiniteMeasure μ]
  {f g : (J × X) × Q → ℂ}

/-- Uniform spectral norm control over a base space. -/
def UniformSquareMass (σ : Measure X) (f : (J × X) × Q → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q,
    squareMass (Measure.count.prod σ) (fun o => ENNReal.ofReal ‖f (o, q)‖) ≤ C

theorem UniformSquareMass.series (hf : UniformSquareMass σ f) (hg : UniformSquareMass σ g)
    (a : ℂ) : SeriesIntegrable (μ.prod σ) (fun j z =>
      f ((j, z.2), z.1) * starRingEnd ℂ (g ((j, z.2), z.1)) / a) := by
  obtain ⟨mf, C, hc, hC⟩ := hf
  obtain ⟨mg, B, hb, hB⟩ := hg
  let p := fun j (z : Q × X) => f ((j, z.2), z.1) * starRingEnd ℂ (g ((j, z.2), z.1)) / a
  have mp (j) : Measurable (p j) := by
    have h : Measurable (fun z : Q × X => ((j, z.2), z.1)) := by fun_prop
    exact ((mf.comp h).mul (continuous_star.measurable.comp (mg.comp h))).div_const _
  let m : Measure (J × X) := Measure.count.prod σ
  have hq (q : Q) : (∑' j, ∫⁻ x, ‖p j (q, x)‖ₑ ∂σ) ≤ C * B * ‖a⁻¹‖ₑ := by
    let u := fun o => ENNReal.ofReal ‖f (o, q)‖
    let v := fun o => ENNReal.ofReal ‖g (o, q)‖
    have hu : Measurable u := (mf.comp measurable_prodMk_right).norm.ennreal_ofReal
    have hv : Measurable v := (mg.comp measurable_prodMk_right).norm.ennreal_ofReal
    have h := lintegral_density_le_squareMass (m := m) hv hu
    rw [lintegral_withDensity_eq_lintegral_mul m hu hv] at h
    have h' := mul_le_mul' (h.trans (mul_le_mul' (hC q) (hB q))) (le_refl ‖a⁻¹‖ₑ)
    rw [← lintegral_mul_const _ (hu.mul hv), lintegral_prod _ (((hu.mul hv).mul_const _).aemeasurable),
      lintegral_count] at h'
    simpa only [p, u, v, Pi.mul_apply, div_eq_mul_inv, ← ofReal_norm, norm_mul, starRingEnd_apply,
      norm_star, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h'
  have ht : (∑' j, ∫⁻ z, ‖p j z‖ₑ ∂μ.prod σ) < ⊤ := by
    simp_rw [fun j => lintegral_prod _ (mp j).enorm.aemeasurable (μ := μ) (ν := σ)]
    rw [← lintegral_tsum (fun j => ((mp j).enorm.lintegral_prod_right').aemeasurable)]
    refine lt_of_le_of_lt (lintegral_mono hq) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc.lt_top hb.lt_top)
      (enorm_lt_top)) (measure_lt_top _ _)
  exact ⟨ht, fun j => ⟨(mp j).aestronglyMeasurable, lt_of_le_of_lt
    (ENNReal.le_tsum (f := fun i => ∫⁻ z, ‖p i z‖ₑ ∂μ.prod σ) j) ht⟩⟩
end
open scoped CategoryTheory.MonObj ContDiff Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicSiegelFactors
  Langlands.Global.ArthurTruncation Langlands.Global.RepresentationGrowth
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G
variable {J X : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
  [MeasurableSpace X] (σ : Measure X) [SigmaFinite σ]
  (α : characterLattice T) (Y : V T)
  (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "dQ" => normOneRationalQuotientHaarMeasure F G
local notation "Λ" => normOneTruncation hG hi D hK hρ

include hν hα hY in
theorem SpectralGrowth.truncated_series (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (f g : J → X → A → ℂ)
    (hf : SpectralGrowth atlas rho (Measure.count.prod σ) (Function.uncurry f))
    (hg : SpectralGrowth atlas rho (Measure.count.prod σ) (Function.uncurry g)) (a : ℂ) :
    ∀ᶠ R : ℝ in atTop, SeriesIntegrable ((dQ).prod σ) (fun j z =>
      truncatedProduct hG hi D hK hρ Y f g R j z / a) := by
  let : IsFiniteMeasure dQ := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  have h (u : J → X → A → ℂ)
      (hu : SpectralGrowth atlas rho (Measure.count.prod σ) (Function.uncurry u)) :
      ∀ᶠ R : ℝ in atTop, UniformSquareMass σ (fun z : (J × X) × Q₁ =>
        Λ (R • Y) (fun y => u z.1.1 z.1.2 y) z.2.out) := by
    obtain ⟨c, ht⟩ := SpectralGrowth.truncated atlas hG hi hν D hK hρ rho _ _ hN hr hu
    filter_upwards [(tendsto_id.atTop_mul_const hY).eventually (eventually_gt_atTop c)] with R hR
    have he : ∀ β ∈ simpleRelativeRoots i ν, c < eval T β (R • Y) := by
      rw [hα]
      rintro β (rfl : β = α)
      rw [map_smul, smul_eq_mul]
      exact hR
    obtain ⟨hm, B, hb, hle⟩ := ht _ he
    exact ⟨hm, B, hb, fun q => hle q.out⟩
  filter_upwards [h f hf, h g hg] with R h₁ h₂ using UniformSquareMass.series h₁ h₂ a

end Langlands.KazhdanPatterson.RankTwoMoments

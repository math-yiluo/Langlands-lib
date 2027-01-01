import Langlands.Covering.KazhdanPatterson.KPLineGramFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPTruncatedGramFiniteProof
import Langlands.Global.AdelicInducedConvolutionSmooth
import Langlands.Global.ArthurTruncationFamilyMeasurability

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported ENNReal ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation RankTwoMoments

local notation "X₁" => (Fin 1 → ℝ)
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

private theorem line_memLp {Q : Type} [MeasurableSpace Q] {m : Measure Q} [SFinite m]
    (f : X₁ → Q → ℂ) (hm : ∀ x, Measurable (f x))
    (h : Integrable (fun z : Q × X₁ => f z.2 z.1 * conj (f z.2 z.1)) (m.prod ω)) :
    ∀ᵐ t : ℝ ∂volume, MemLp (f (fun _ => t)) 2 m := by
  let : SFinite ω := by unfold spectralMeasure; infer_instance
  have ha := h.prod_left_ae
  unfold spectralMeasure at ha
  rw [Measure.ae_ennreal_smul_measure_iff (by simp),
    Measure.ae_ennreal_smul_measure_iff (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))] at ha
  filter_upwards [(volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae ha] with t ht
  apply (memLp_two_iff_integrable_sq_norm (hm _).aestronglyMeasurable).mpr
  change Integrable (fun q => f (fun _ => t) q * conj (f (fun _ => t) q)) m at ht
  simpa only [norm_mul, Complex.norm_conj, sq] using ht.norm

/-- Square integrability of both slices at a finite set of radii permits
simultaneous interpolation of their Gram entries. -/
theorem kpLineGramFinite : KPLineGramFiniteStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν D J K hK hk er hρ hK₀ L Z α Y hα hY N rho hN hr
    I _ _ _ κ E he u v hu hv B P A
  have hle : rationalSubgroup F G ≤ RestrictionSplitCentre.canonicalRationalSubgroup F G :=
    RestrictionSplitCentre.principal_le_rationalSubgroup F G
      (RestrictionSplitCentre.canonicalRestrictionTorus F G)
      (RestrictionSplitCentre.canonicalRestrictionComponent F G)
  have hrat (j : I) (x : X₁) : IsLeftInvariantUnder F G (rationalSubgroup F G)
      (E j (imaginaryParameter F _ (er x).val)) := fun r h => he.1.2.2.1 (j,x) r (hle h)
  let M := normOneRationalQuotientHaarMeasure F G
  let H := fun (a : C_c(AdelicGroupPoints F G, ℂ)) (R : ℝ) (j : I) (x : X₁) =>
    normOneRationalRestriction (truncation hG hi D hK₀ hρ (R • Y) (lineConvolution er E a j x))
  have hsl (a : C_c(AdelicGroupPoints F G, ℂ)) (ha : IsAdelicTestFunction F G a) :
      ∀ᶠ R : ℝ in atTop, ∀ᵐ t : ℝ ∂volume, ∀ j, MemLp (H a R j (fun _ => t)) 2 M := by
    filter_upwards [(he.truncation hi hν D hK₀ hρ α Y hα hY hN hr ha ha).1] with R hR
    refine ae_all_iff.mpr fun j => line_memLp (H a R j) ?_ ?_
    · intro x
      let g := lineConvolution er E a j x
      have hc : Continuous g := continuous_rightConvolution_of_continuous a.continuous
        a.hasCompactSupport (he.1.2.1 (j,x))
      have hi' : IsLeftInvariantUnder F G (rationalSubgroup F G) g :=
        rightConvolution_isLeftInvariantUnder (hrat j x)
      have hm := measurable_normOneTruncation_family hG hi hν D hK₀ hρ (R • Y)
        (f := fun _ : Unit => fun z : normOneSubgroup F G => g z)
        (hc.measurable.comp (measurable_subtype_coe.comp measurable_snd))
        (fun _ r hr' z => hi' _ (rationalNormOneSubgroupInclusion F G ⟨r, hr'⟩).property z)
      have hq := hm.comp (measurable_const (a := ()) |>.prodMk
        (measurable_id (α := NormOneRationalQuotient F G)))
      unfold H normOneRationalRestriction
      simpa only [Function.comp_def, id_eq, normOneTruncation_restrict hG hi D hK₀ hρ hν, g] using hq
    · have hj := hR.2 j
      unfold truncatedProduct at hj
      simpa only [M, H, normOneRationalRestriction, normOneTruncation_restrict hG hi D hK₀ hρ hν] using hj
  obtain ⟨R₀, h₀⟩ := eventually_atTop.1 ((hsl u hu).and (hsl v hv))
  refine ⟨R₀, fun S hS => ?_⟩
  have hboth := ae_all_iff.mpr fun r : S =>
    let h := h₀ r.val (hS r.val r.property).le
    h.1.and h.2
  filter_upwards [hboth] with t ht
  intro j
  let x : X₁ := fun _ => t
  let f := E j (imaginaryParameter F _ (er x).val)
  obtain ⟨a,b,ha,hfa,hb,hfb,hEq⟩ := kpTruncatedGramFinite F G _ hG.smoothDimension_spec
    T i ν hG hi hν D K hK₀ hρ hk f (he.1.2.1 (j,x)) (hrat j x) S
    (fun r => r.val • Y) u v hu hv (fun r => (ht r).1 j) (fun r => (ht r).2 j)
  let a' : C_c(AdelicGroupPoints F G, ℂ) := ⟨⟨a,hfa.1⟩,hfa.2.1⟩
  let b' : C_c(AdelicGroupPoints F G, ℂ) := ⟨⟨b,hfb.1⟩,hfb.2.1⟩
  refine ⟨a',b',ha,hfa,hb,hfb,fun R hR => ?_⟩
  have hp (c d : C_c(AdelicGroupPoints F G, ℂ)) : P c d R j t =
      (Z.haarFactor : ℂ) * ∫ q, H c R j x q * conj (H d R j x q) ∂M := by
    have h := lineGram_lineIntegral hG hi D J hK er hρ hK₀ L Z Y E (B c) (B d) c d
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) R j t
    simpa only [truncatedProduct, normOneTruncation_restrict hG hi D hK₀ hρ hν,
      P, H, normOneRationalRestriction, x] using h
  rw [hp, hp]
  exact congrArg ((Z.haarFactor : ℂ) * ·) (hEq ⟨R,hR⟩)

end Langlands.KazhdanPatterson

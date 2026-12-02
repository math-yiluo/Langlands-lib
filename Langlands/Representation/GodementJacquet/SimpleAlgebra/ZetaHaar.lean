import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaWeights
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-! # Additive and multiplicative Haar measures for simple algebra zeta integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.RankinSelberg
open scoped NNReal ENNReal Pointwise

universe u

private theorem distribHaarChar_of_map_inverse {A G : Type u}
    [AddCommGroup A] [Group G] [DistribMulAction G A] [TopologicalSpace A]
    [T2Space A] [LocallyCompactSpace A] [ContinuousConstSMul G A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular]
    (g : G) (r : ℝ≥0) (h : μ.map (g⁻¹ • ·) = r • μ) : distribHaarChar A g = r := by
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds (0 : A)
  apply distribHaarChar_eq_of_measure_smul_eq_mul
    (measure_pos_of_mem_nhds μ hCn).ne' hCc.measure_ne_top
  change DomMulAct.mk g • μ = r • μ at h
  have he := congrArg (fun ν : Measure A => ν C) h
  rw [domSMul_apply, coe_nnreal_smul_apply] at he
  exact he

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

private theorem fieldDistribHaarChar (a : F.Carrierˣ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    distribHaarChar F.Carrier a = (T.normalizedAbsUnits a : ℝ≥0) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  borelize F.Carrier
  have := T.fieldT2
  let ν : Measure F.Carrier := Measure.addHaar
  have : ν.Regular := T.haarMeasure_regular ν
  apply distribHaarChar_of_map_inverse ν
  simpa only [Units.smul_def, smul_eq_mul, map_inv, Units.val_inv_eq_inv_val, inv_inv] using
    padicScalarHaarScaling F T ν a⁻¹

variable {B : Type u} [Ring B] [Algebra F.Carrier B]
  [FiniteDimensional F.Carrier B] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

/-- The additive modulus of multiplication by a unit is the normalized absolute value of
its regular norm. -/
theorem distribHaarChar_eq_regularNorm [IsTopologicalRing B] [LocallyCompactSpace B]
    [T2Space B] [SecondCountableTopology B] (μ : Measure B) [μ.IsAddHaarMeasure]
    (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      distribHaarChar B g = T.normalizedAbsHom (Algebra.norm F.Carrier (g : B)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have h := map_mul_left_addHaar_algebra (F := F.Carrier) μ g⁻¹
  rw [map_inv, fieldDistribHaarChar T, map_inv, Units.val_inv_eq_inv_val, inv_inv] at h
  exact distribHaarChar_of_map_inverse μ g _ h

/-- The reciprocal of the regular norm modulus on units. -/
def simpleHaarDensity (g : Bˣ) : ℝ≥0 := T.normalizedAbsHom (Algebra.norm F.Carrier (g⁻¹ : Bˣ).val)

omit [MeasurableSpace B] [BorelSpace B] in
theorem continuous_simpleHaarDensity :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], Continuous (simpleHaarDensity T : Bˣ → ℝ≥0) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  exact T.continuous_normalizedAbsHom.comp (continuous_regularNorm.comp
    (Units.continuous_val.comp continuous_inv))

/-- Additive Haar pushforward under left multiplication by a unit. -/
theorem map_mul_left_addHaar_eq_simpleHaarDensity (μ : Measure B) [μ.IsAddHaarMeasure]
    (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      μ.map (fun x => (g : B) * x) = simpleHaarDensity T g • μ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  rw [map_mul_left_addHaar_algebra (F := F.Carrier), ← map_inv, fieldDistribHaarChar T]
  rfl

variable [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The multiplicative Haar measure in additive unit coordinates. -/
def simpleUnitHaar (μ : Measure B) : Measure Bˣ :=
  (μ.comap Units.val).withDensity (fun g => (simpleHaarDensity T g : ℝ≥0∞))

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
private theorem units_openEmbedding :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], IsOpenEmbedding (Units.val : Bˣ → B) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  exact BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier)

/-- Additive Haar weighted by the reciprocal regular norm is multiplicative Haar. -/
theorem simpleUnitHaar_isHaarMeasure (μ : Measure B) [μ.IsAddHaarMeasure] :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], (simpleUnitHaar T μ).IsHaarMeasure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have := T.fieldT2
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F.Carrier B
  have : TotallySeparatedSpace B := by
    apply totallySeparatedSpace_iff_exists_isClopen.mpr
    intro x y hxy
    have h₀ : (0 : B) ∈ ({y - x} : Set B)ᶜ := by
      simpa only [mem_compl_iff, mem_singleton_iff, eq_comm] using sub_ne_zero.mpr hxy.symm
    obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_subset _
      (isOpen_compl_singleton.mem_nhds h₀)
    let U := (fun a : B => a - x) ⁻¹' (L : Set B)
    have hs : Continuous (fun a : B => a - x) := continuous_id.sub continuous_const
    refine ⟨U, ⟨hLc.isClosed.preimage hs, hLo.preimage hs⟩, ?_, ?_⟩
    · change x - x ∈ L
      rw [sub_self]
      exact L.zero_mem
    · exact fun hy => (hL hy) rfl
  have hval := units_openEmbedding T (B := B)
  have : TotallyDisconnectedSpace Bˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨w, _, hw, hH⟩ := unitHaarDensity hval μ
  have he (g : Bˣ) : (w g : ℝ≥0∞) = simpleHaarDensity T g := by
    rw [hw, ← ENNReal.coe_inv (distribHaarChar_pos (A := B) (g := g)).ne', ← map_inv,
      distribHaarChar_eq_regularNorm T μ]
    rfl
  simpa only [he, simpleUnitHaar] using hH

/-- The unit Haar measure for a simple algebra of characteristic zero is right invariant. -/
theorem simpleUnitHaar_isMulRightInvariant [IsSimpleRing B]
    (μ : Measure B) [μ.IsAddHaarMeasure] :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], (simpleUnitHaar T μ).IsMulRightInvariant := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have hval := units_openEmbedding T (B := B)
  have : T2Space Bˣ := hval.isEmbedding.t2Space
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  have := simpleUnitHaar_isHaarMeasure T μ
  exact unitGroupUnimodularity F.Carrier B (simpleUnitHaar T μ)

variable {n : ℕ} [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]

omit [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
private theorem simpleHaarDensity_smul_integrand
    (hn : Module.finrank F.Carrier B = n ^ 2) (Φ f : B → ℂ) (s : ℂ) (g : Bˣ) :
    simpleHaarDensity T g • (Φ g * f g * simpleWeight T n g s) =
      simpleZetaIntegrand T.normalizedAbs n Φ f s (g : B) := by
  have hw : simpleWeight T n g⁻¹ n = simpleWeight T n g (-n) := by
    have he := simpleWeight_mul T hn g⁻¹ g n
    rw [inv_mul_cancel, simpleWeight_one] at he
    have he' := simpleWeight_add T (n := n) g (-n : ℂ) n
    rw [neg_add_cancel, show simpleWeight T n g 0 = 1 by simp [simpleWeight, spectralPoint]] at he'
    exact mul_right_cancel₀ (simpleWeight_ne_zero T g n) (he.symm.trans he')
  rw [simpleZetaIntegrand, reducedNormPower_eq_simpleWeight T hn, sub_eq_add_neg, simpleWeight_add]
  change ((simpleHaarDensity T g : ℝ) : ℂ) * (Φ g * f g * _) = _
  rw [simpleHaarDensity, PadicField.TopologicalData.normalizedAbsHom_coe,
    ← simpleWeight_degree T hn g⁻¹, hw]
  ring

/-- Zeta convergence on the algebra is equivalent to convergence in multiplicative Haar
coordinates when the coefficient vanishes at nonunits. -/
theorem integrable_simpleZetaIntegrand_iff (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) (Φ f : B → ℂ) (hf : ∀ x, ¬ IsUnit x → f x = 0) (s : ℂ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      Integrable (simpleZetaIntegrand T.normalizedAbs n Φ f s) μ ↔
      Integrable (fun g : Bˣ => Φ g * f g * simpleWeight T n g s) (simpleUnitHaar T μ) := by
  let := T.topology
  intro _
  have hval := (units_openEmbedding T (B := B)).measurableEmbedding
  have hs : Function.support (simpleZetaIntegrand T.normalizedAbs n Φ f s) ⊆
      Set.range (Units.val : Bˣ → B) := by
    intro x hx
    by_contra hnu
    exact hx (by simp [simpleZetaIntegrand, hf x (fun ⟨g, hg⟩ => hnu ⟨g, hg⟩)])
  rw [← integrableOn_iff_integrable_of_support_subset hs, hval.integrableOn_range_iff_comap,
    simpleUnitHaar,
    integrable_withDensity_iff_integrable_smul (continuous_simpleHaarDensity T).measurable]
  simp only [Function.comp_def, simpleHaarDensity_smul_integrand T hn]

/-- The additive zeta integral equals the reduced norm Mellin integral on units. -/
theorem simpleZetaIntegral_eq_unitIntegral (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) (Φ f : B → ℂ) (hf : ∀ x, ¬ IsUnit x → f x = 0) (s : ℂ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      simpleZetaIntegral T.normalizedAbs n μ Φ f s =
      ∫ g : Bˣ, Φ g * f g * simpleWeight T n g s ∂simpleUnitHaar T μ := by
  let := T.topology
  intro _
  have hval := (units_openEmbedding T (B := B)).measurableEmbedding
  rw [simpleUnitHaar,
    integral_withDensity_eq_integral_smul (continuous_simpleHaarDensity T).measurable]
  simp only [simpleHaarDensity_smul_integrand T hn]
  rw [← hval.integral_map, hval.map_comap, simpleZetaIntegral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [simpleZetaIntegrand, hf x (fun ⟨g, hg⟩ => hx ⟨g, hg⟩)]

end Langlands.GodementJacquet.SimpleAlgebra

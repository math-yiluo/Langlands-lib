import Langlands.BaseChange.ArchimedeanLeviRadicalScaling
import Langlands.BaseChange.ContinuousParabolicConstantTerm

/-! # The constant term of an archimedean convolution square -/

noncomputable section

open MeasureTheory Topology
open ComplexConjugate
open scoped NNReal ENNReal CompactlySupported

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.HarmonicAnalysis

universe u

set_option autoImplicit false
set_option maxRecDepth 4096

variable {F : Type u} [NormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} (B : BlockShape n) (K : Subgroup (GeneralLinear n F)) [CompactSpace K]

local notation "G" => GeneralLinear n F
local notation "M" => B.Levi F
local notation "U" => B.unipotentRadical F
local notation "ιM" => B.leviEmbedding F
local notation "ιU" => (fun u : U => ((u : B.parabolic F) : G))
local notation "d" => archimedeanLeviHalfModulus B

private def lowerRadicalKernel (α : C_c(G, ℂ)) : C_c(U × ((K × K) × M), ℂ) := by
  let j : U × M → G := fun p => ιU p.1 * ιM p.2
  have hj : IsClosedEmbedding j := (B.isClosed_parabolic F).isClosedEmbedding_subtypeVal.comp
    (B.decompositionHomeomorph F).symm.isClosedEmbedding
  let translate : (K × K) × G → G := fun p => (p.1.1 : G)⁻¹ * p.2 * (p.1.2 : G)⁻¹
  have hTranslate : Continuous translate :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv).mul continuous_snd).mul
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv)
  let S := j ⁻¹' (translate '' (Set.univ ×ˢ tsupport α))
  have hS : IsCompact S := hj.isCompact_preimage
    ((isCompact_univ.prod α.hasCompactSupport).image hTranslate)
  let test : U × ((K × K) × M) → ℂ := fun p => α ((p.2.1.1 : G) * j (p.1, p.2.2) * (p.2.1.2 : G))
  refine ⟨⟨test, ?_⟩, ?_⟩
  · have hk₁ : Continuous fun p : U × ((K × K) × M) => (p.2.1.1 : G) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
    have hk₂ : Continuous fun p : U × ((K × K) × M) => (p.2.1.2 : G) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    exact α.continuous.comp ((hk₁.mul
      (hj.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul hk₂)
  · refine HasCompactSupport.of_support_subset_isCompact
      ((hS.image continuous_fst).prod (isCompact_univ.prod (hS.image continuous_snd))) ?_
    intro p hp
    have hpt : (p.1, p.2.2) ∈ S := by
      let g := (p.2.1.1 : G) * j (p.1, p.2.2) * (p.2.1.2 : G)
      refine ⟨(p.2.1, g), ⟨Set.mem_univ _, subset_tsupport α hp⟩, ?_⟩
      change (p.2.1.1 : G)⁻¹ * g * (p.2.1.2 : G)⁻¹ = _
      dsimp only [g]
      group
    exact ⟨⟨_, hpt, rfl⟩, Set.mem_univ _, ⟨_, hpt, rfl⟩⟩

section Kernel

variable [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
  (ν : Measure (B.unipotentRadical F)) [IsFiniteMeasureOnCompacts ν]

/-- The normalized radical integral of a test with independent left and right compact
parameters. It is continuous and compactly supported jointly in the three parameters. -/
def normalizedLeviRadicalKernel (α : C_c(G, ℂ)) : C_c((K × K) × M, ℂ) := by
  let J := Langlands.QuotientIntegration.compactIntegralFullFactor U ν (lowerRadicalKernel B K α)
  have hw' : Continuous (fun p : (K × K) × M => (d p.2 : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp ((continuous_archimedeanLeviHalfModulus B).comp continuous_snd)).inv₀
      (fun p => Complex.ofReal_ne_zero.mpr (archimedeanLeviHalfModulus_pos B p.2).ne')
  exact ⟨⟨fun p => ((d p.2 : ℂ)⁻¹) * J p, hw'.mul J.continuous⟩, J.hasCompactSupport.mul_left⟩

@[simp] theorem normalizedLeviRadicalKernel_apply (α : C_c(G, ℂ)) (k' k : K) (m : M) :
    normalizedLeviRadicalKernel B K ν α ((k', k), m) = (d m : ℂ)⁻¹ *
      ∫ u, α ((k' : G) * ιU u * ιM m * (k : G)) ∂ν := by
  change (d m : ℂ)⁻¹ * (∫ u, α ((k' : G) * (ιU u * ιM m) * (k : G)) ∂ν) = _
  simp only [mul_assoc]

end Kernel

section Integrals

variable [MeasurableSpace F] [MeasurableSpace (GeneralLinear n F)] [MeasurableSpace (B.Levi F)]
  [MeasurableSpace K] [MeasurableSpace (B.unipotentRadical F)]
  (ν : Measure (B.unipotentRadical F)) (μG : Measure (GeneralLinear n F)) (μM : Measure (B.Levi F))
  (κ : Measure K)

set_option hygiene false in local notation "j" =>
  (fun p : (M × U) × K => (p.2 : G) * ιU p.1.2 * ιM p.1.1)

/-- For a fixed right compact parameter, the normalized radical integral of a
correlation on the ambient group is the average of correlations on the Levi. -/
def ArchimedeanParabolicCorrelationStatement [SecondCountableTopology F]
    [BorelSpace F] [BorelSpace G] [BorelSpace M] [BorelSpace K] [BorelSpace U]
    [ν.IsHaarMeasure] [SFinite ν] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [SFinite μG] [SFinite μM] [SFinite κ] : Prop :=
  ∀ (c : ℝ≥0), 0 < c → μG = c • Measure.map j ((μM.prod ν).prod κ) →
  ∀ (α : C_c(G, ℂ)) (k : K) (m : M),
    (d m : ℂ) * (∫ u, ∫ x, conj (α x) *
      α (x * ((k : G)⁻¹ * (ιM m * ιU u) * (k : G))) ∂μG ∂ν) =
    (c : ℂ) * ∫ k' : K, ∫ a,
      conj (normalizedLeviRadicalKernel B K ν α ((k', k), a)) *
        normalizedLeviRadicalKernel B K ν α ((k', k), a * m) ∂μM ∂κ

variable [SecondCountableTopology F] [BorelSpace F] [BorelSpace (GeneralLinear n F)]
  [BorelSpace (B.Levi F)] [BorelSpace K] [BorelSpace (B.unipotentRadical F)]
  [ν.IsHaarMeasure] [SFinite ν] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  [SFinite μG] [SFinite μM] [SFinite κ]

omit [NormedAlgebra ℝ F] [FiniteDimensional ℝ F] [CompactSpace ↥K] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace ↥K] [BorelSpace ↥K] [MeasurableSpace U] [BorelSpace U] in
private theorem continuous_compactRadicalLevi : Continuous j :=
  ((continuous_subtype_val.comp continuous_snd).mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).mul
      ((B.leviEmbeddingContinuous F).continuous.comp (continuous_fst.comp continuous_fst))

omit [NormedAlgebra ℝ F] [FiniteDimensional ℝ F] [CompactSpace ↥K] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace ↥K] [BorelSpace ↥K] [SFinite ν]
  [μG.IsMulRightInvariant] [SFinite μG] in
private theorem integrable_radicalCorrelation (α : C_c(G, ℂ)) (m : M) (k : K) :
    Integrable (fun p : G × U => conj (α (p.1 * (k : G))) *
      α (p.1 * ιM m * ιU p.2 * (k : G))) (μG.prod ν) := by
  let e : G × G ≃ₜ G × G :=
    { toFun := fun p => (p.1 * k, p.1 * ιM m * p.2 * k)
      invFun := fun p => (p.1 * (k : G)⁻¹, (p.1 * (k : G)⁻¹ * ιM m)⁻¹ * p.2 * (k : G)⁻¹)
      left_inv := by intro p; ext <;> simp only <;> group
      right_inv := by intro p; ext <;> simp only <;> group
      continuous_toFun := (continuous_fst.mul continuous_const).prodMk
        (((continuous_fst.mul continuous_const).mul continuous_snd).mul continuous_const)
      continuous_invFun := (continuous_fst.mul continuous_const).prodMk
        ((((continuous_fst.mul continuous_const).mul continuous_const).inv.mul continuous_snd).mul
          continuous_const) }
  let f : G × G → ℂ := fun p => conj (α p.1) * α p.2
  have hfc : Continuous f := (Complex.continuous_conj.comp (α.continuous.comp continuous_fst)).mul
    (α.continuous.comp continuous_snd)
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (α.hasCompactSupport.prod α.hasCompactSupport) ?_
    intro p hp
    have h := mul_ne_zero_iff.mp hp
    exact ⟨subset_tsupport _ (fun h₀ => h.1 (by simp [h₀])), subset_tsupport _ h.2⟩
  have hEmb : IsClosedEmbedding (e ∘ fun p : G × U => (p.1, ιU p.2)) :=
    e.isClosedEmbedding.comp (IsClosedEmbedding.id.prodMap (ParabolicConstantTerm.isClosedEmbedding_radicalVal B))
  exact (hfc.comp hEmb.continuous).integrable_of_hasCompactSupport (hfs.comp_isClosedEmbedding hEmb)

omit [CompactSpace ↥K] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace ↥K] [BorelSpace ↥K] [SFinite ν] in
set_option maxHeartbeats 1500000 in
private theorem integrate_leviRadicalShift (α : C_c(G, ℂ)) (k' k : K) (a m : M) (u : U) :
    (∫ z, α ((k' : G) * ιU u * ιM a * ιM m * ιU z * (k : G)) ∂ν) =
      (((d (a * m)) ^ 2 : ℝ)⁻¹ : ℝ) • ∫ z, α ((k' : G) * ιU z * ιM (a * m) * (k : G)) ∂ν := by
  let f : U → ℂ := fun z => α ((k' : G) * ιU z * ιM (a * m) * (k : G))
  have hf : Continuous f := α.continuous.comp
    (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).mul continuous_const)
  have hShift : Continuous (fun z : U => (a * m, z)) := continuous_const.prodMk continuous_id
  have hc : Measurable (B.leviAction F (a * m)) :=
    ((B.continuous_leviAction F).comp hShift).measurable
  have hmap := integral_map (μ := ν) hc.aemeasurable
    ((hf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z => f (u * z)) (ν.map (B.leviAction F (a * m))))
  rw [archimedeanLeviRadicalScaling B (a * m) ν, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))] at hmap
  change ((d (a * m) ^ 2)⁻¹ : ℝ) • (∫ z, f (u * z) ∂ν) =
    ∫ z, f (u * B.leviAction F (a * m) z) ∂ν at hmap
  rw [integral_mul_left_eq_self] at hmap
  change _ = ((d (a * m) ^ 2)⁻¹ : ℝ) • (∫ z, f z ∂ν)
  rw [hmap]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have hc' : ιU (B.leviAction F (a * m) z) =
      ιM (a * m) * ιU z * (ιM (a * m))⁻¹ := rfl
  change α ((k' : G) * ιU u * ιM a * ιM m * ιU z * (k : G)) =
    α ((k' : G) * (ιU u * ιU (B.leviAction F (a * m) z)) * ιM (a * m) * (k : G))
  rw [hc', map_mul ιM a m]
  congr 1
  group

set_option maxHeartbeats 3200000 in
set_option maxHeartbeats 5200000 in
theorem archimedeanParabolicCorrelation : ArchimedeanParabolicCorrelationStatement B K ν μG μM κ := by
  intro c hc hG α k m
  have hGL (k : ℕ) : SecondCountableTopology (GeneralLinear k F) := by
    let : SecondCountableTopology (Matrix (Fin k) (Fin k) F) :=
      inferInstanceAs (SecondCountableTopology (Fin k → Fin k → F))
    let : SecondCountableTopology (Matrix (Fin k) (Fin k) F)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    exact Units.isInducing_embedProduct.secondCountableTopology
  let : SecondCountableTopology G := hGL n
  let : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) := fun i => hGL (B.size i)
  let : SecondCountableTopology M := inferInstanceAs
    (SecondCountableTopology (∀ i, GeneralLinear (B.size i) F))
  let : SecondCountableTopology (B.parabolic F) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let f : G × U → ℂ := fun p => conj (α (p.1 * (k : G))) *
    α (p.1 * ιM m * ιU p.2 * (k : G))
  have hf : Integrable f (μG.prod ν) := integrable_radicalCorrelation B K ν μG α m k
  have hshift (u : U) : (∫ x, conj (α x) *
      α (x * ((k : G)⁻¹ * (ιM m * ιU u) * (k : G))) ∂μG) = ∫ x, f (x, u) ∂μG := by
    rw [← integral_mul_right_eq_self (μ := μG) (fun x => conj (α x) *
      α (x * ((k : G)⁻¹ * (ιM m * ιU u) * (k : G)))) (k : G)]
    simp only [f, mul_assoc, mul_inv_cancel_left]
  let h : G → ℂ := fun x => ∫ u, f (x, u) ∂ν
  have hh : Integrable h μG := hf.integral_prod_left
  have hj := continuous_compactRadicalLevi B K
  have hmap : Integrable h (Measure.map j ((μM.prod ν).prod κ)) := by
    rw [hG] at hh
    exact (integrable_smul_measure (by exact_mod_cast hc.ne') ENNReal.coe_ne_top).mp hh
  have hP : Integrable (fun p => h (j p)) ((μM.prod ν).prod κ) :=
    (integrable_map_measure hmap.aestronglyMeasurable hj.measurable.aemeasurable).mp hmap
  have hprod : (∫ u, ∫ x, conj (α x) *
        α (x * ((k : G)⁻¹ * (ιM m * ιU u) * (k : G))) ∂μG ∂ν) =
      (c : ℂ) * ∫ k' : K, ∫ p : M × U, h (j (p, k')) ∂(μM.prod ν) ∂κ := by
    simp only [hshift]
    rw [← integral_prod_symm f hf, integral_prod f hf]
    change (∫ x, h x ∂μG) = _
    rw [hG]
    change (∫ x, h x ∂(c : ℝ≥0∞) • Measure.map j ((μM.prod ν).prod κ)) = _
    rw [integral_smul_measure,
      integral_map hj.measurable.aemeasurable hmap.aestronglyMeasurable, integral_prod_symm _ hP]
    simp only [ENNReal.coe_toReal, Complex.real_smul]
  rw [hprod, mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hP.prod_left_ae] with k' hk'
  have hk'' : Integrable (fun p : M × U => h (j (p, k'))) (μM.prod ν) := hk'
  rw [integral_prod _ hk'', ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  let A (b : M) := ∫ u, α ((k' : G) * ιU u * ιM b * (k : G)) ∂ν
  have hInner (u : U) : h (j ((a, u), k')) = conj (α ((k' : G) * ιU u * ιM a * (k : G))) *
      ((((d (a * m)) ^ 2 : ℝ)⁻¹ : ℂ) * A (a * m)) := by
    dsimp only [h, f]
    rw [integral_const_mul, integrate_leviRadicalShift B K ν α k' k a m u, Complex.real_smul,
      Complex.ofReal_inv]
  simp only [hInner, integral_mul_const, integral_conj, normalizedLeviRadicalKernel_apply]
  change (d m : ℂ) * (conj (A a) * (((d (a * m) ^ 2 : ℝ) : ℂ)⁻¹ * A (a * m))) =
    conj ((d a : ℂ)⁻¹ * A a) * ((d (a * m) : ℂ)⁻¹ * A (a * m))
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow,
    archimedeanLeviHalfModulus_mul, Complex.ofReal_mul]
  have ha : (d a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanLeviHalfModulus_pos B a).ne'
  have hm : (d m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanLeviHalfModulus_pos B m).ne'
  field_simp [ha, hm]

end Integrals

end Langlands.BaseChange

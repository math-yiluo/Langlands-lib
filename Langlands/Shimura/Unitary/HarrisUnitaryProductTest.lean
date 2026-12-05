import Langlands.Shimura.Unitary.HarrisUnitaryTestIntertwiner
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Representation.Unitary.IntegratedOperator

/-!
# Integrating the Harris unitary product test

Multiplication identifies the real unitary group with the product of its
distinguished factor and the kernel of projection to that factor. For the
product Haar measure, integration of a product test is integration in the
distinguished factor after averaging over the compact complement.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "inc" => harrisFactorInclusion n d

theorem continuous_harrisFactorProjection : Continuous (harrisFactorProjection n d) := by
  refine continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact continuous_pi fun _ => (continuous_apply d).comp
      (Units.continuous_val.comp continuous_subtype_val)
  · exact continuous_pi fun _ => (continuous_apply d).comp
      (Units.continuous_coe_inv.comp continuous_subtype_val)

theorem continuous_harrisFactorComplementPart : Continuous (harrisFactorComplementPart n d) := by
  apply continuous_induced_rng.2
  change Continuous fun g : G₀ => (inc (harrisFactorProjection n d g))⁻¹ * g
  exact (((continuous_harrisFactorInclusion n d).comp continuous_harrisFactorProjection).inv).mul
    continuous_id

/-- Multiply the embedded distinguished factor and the compact complement. -/
def harrisUnitaryProductEquiv : G₁ × Kc ≃ₜ* G₀ where
  toFun p := inc p.1 * (p.2 : G₀)
  invFun g := (harrisFactorProjection n d g, harrisFactorComplementPart n d g)
  left_inv p := by
    have hp : harrisFactorProjection n d (inc p.1 * (p.2 : G₀)) = p.1 := by
      rw [_root_.map_mul, harrisFactorProjection_inclusion, MonoidHom.mem_ker.mp p.2.2, mul_one]
    refine Prod.ext hp (Subtype.ext ?_)
    rw [harrisFactorComplementPart_coe, hp, inv_mul_cancel_left]
  right_inv := harrisFactorInclusion_mul_complementPart
  map_mul' p q := by
    change inc (p.1 * q.1) * ((p.2 : G₀) * (q.2 : G₀)) =
      (inc p.1 * (p.2 : G₀)) * (inc q.1 * (q.2 : G₀))
    rw [_root_.map_mul inc p.1 q.1]
    exact (show Commute (inc q.1) (p.2 : G₀) from
      harrisFactorInclusion_commute_complement q.1 p.2).mul_mul_mul_comm _ _
  continuous_toFun := ((continuous_harrisFactorInclusion n d).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    continuous_harrisFactorProjection.prodMk continuous_harrisFactorComplementPart

set_option hygiene false in
local notation "e" => harrisUnitaryProductEquiv (n := n) (d := d)

/-- The product of a test at the distinguished factor and a continuous function on the
compact complement, transported to the real unitary group. -/
def harrisUnitaryProductTest (f : C_c(G₁, ℂ)) {χ : Kc → ℂ} (hχ : Continuous χ) : C_c(G₀, ℂ) where
  toFun g := f ((e).symm g).1 * χ ((e).symm g).2
  continuous_toFun := ((f.continuous.comp continuous_fst).mul
    (hχ.comp continuous_snd)).comp (e).symm.continuous
  hasCompactSupport' := by
    let : CompactSpace Kc := compactSpace_harrisFactorComplement
    refine HasCompactSupport.of_support_subset_isCompact
      ((f.hasCompactSupport.prod isCompact_univ).image (e).continuous) ?_
    intro g hg
    refine ⟨(e).symm g, ⟨subset_tsupport f ?_, Set.mem_univ _⟩, (e).apply_symm_apply g⟩
    exact fun hz => hg (mul_eq_zero_of_left hz _)

@[simp]
theorem harrisUnitaryProductTest_apply_product (f : C_c(G₁, ℂ)) {χ : Kc → ℂ}
    (hχ : Continuous χ) (p : G₁ × Kc) :
    harrisUnitaryProductTest f hχ (e p) = f p.1 * χ p.2 := by
  change f ((e).symm (e p)).1 * χ ((e).symm (e p)).2 = _
  rw [(e).symm_apply_apply]

section Measure

private local instance : SecondCountableTopology (MatrixAlgebra n) :=
  inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))

private local instance : SecondCountableTopology (MatrixAlgebra n)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

private local instance : SecondCountableTopology (ComplexGroup n) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

private local instance : SecondCountableTopology G₁ :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance : LocallyCompactSpace G₁ :=
  locallyCompactSpace_harrisUnitaryGroup

variable [MeasurableSpace Kc] [BorelSpace Kc] [MeasurableSpace G₀] [BorelSpace G₀]

/-- The product measure in the distinguished-factor and compact-complement coordinates. -/
def harrisUnitaryProductHaar (μU : Measure G₁) (ν : Measure Kc) : Measure G₀ :=
  (μU.prod ν).map e

theorem isHaarMeasure_harrisUnitaryProductHaar (μU : Measure G₁) (ν : Measure Kc)
    [μU.IsHaarMeasure] [ν.IsHaarMeasure] : (harrisUnitaryProductHaar μU ν).IsHaarMeasure := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  change ((μU.prod ν).map e).IsHaarMeasure
  exact (e).isHaarMeasure_map _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {σ : G₀ →* E →L[ℂ] E} (hσ : IsContinuousRepresentation σ)
  (μU : Measure G₁) [μU.IsHaarMeasure] (ν : Measure Kc) [ν.IsHaarMeasure]

include hσ

/-- The product-test operator can be integrated first over the compact complement and then
over the distinguished factor. -/
theorem integral_harrisUnitaryProductTest (f : C_c(G₁, ℂ)) {χ : Kc → ℂ} (hχ : Continuous χ)
    (x : E) :
    (∫ g, harrisUnitaryProductTest f hχ g • σ g x ∂harrisUnitaryProductHaar μU ν) =
      ∫ a : G₁, f a • σ (inc a) (∫ c : Kc, χ c • σ c x ∂ν) ∂μU := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  let μ := harrisUnitaryProductHaar μU ν
  let : μ.IsHaarMeasure := isHaarMeasure_harrisUnitaryProductHaar μU ν
  let F (g : G₀) := harrisUnitaryProductTest f hχ g • σ g x
  have hF : Integrable F μ := integrable_testWeightedOrbit μ σ hσ _ x
  have hme := (e).toHomeomorph.measurableEmbedding
  have hCcont : Continuous fun c : Kc => χ c • σ c x :=
    hχ.smul (hσ.comp (continuous_subtype_val.prodMk continuous_const))
  have hC : Integrable (fun c : Kc => χ c • σ c x) ν :=
    hCcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ g, F g ∂μ) = ∫ p, F (e p) ∂μU.prod ν := hme.integral_map _
    _ = ∫ a, ∫ c, F (e (a, c)) ∂ν ∂μU :=
      integral_prod _ (hme.integrable_map_iff.mp hF)
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      calc
        (∫ c : Kc, F (e (a, c)) ∂ν) =
            ∫ c : Kc, f a • σ (inc a) (χ c • σ c x) ∂ν := by
          apply integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
          change harrisUnitaryProductTest f hχ (e (a, c)) • σ (inc a * (c : G₀)) x = _
          rw [harrisUnitaryProductTest_apply_product, _root_.map_mul σ (inc a) (c : G₀)]
          change (f a * χ c) • σ (inc a) (σ c x) = _
          rw [map_smul, mul_smul]
        _ = _ := by rw [integral_smul, (σ (inc a)).integral_comp_comm hC]

omit [MeasurableSpace Kc] [BorelSpace Kc] [MeasurableSpace G₀] [BorelSpace G₀] in
/-- The distinguished-factor integral defines a bounded operator for a unitary action. -/
theorem exists_harrisUnitaryFactorTestOperator
    (hu : ∀ (g : G₀) v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (f : C_c(G₁, ℂ)) :
    ∃ Y : E →L[ℂ] E, ∀ x, Y x = ∫ a : G₁, f a • σ (inc a) x ∂μU := by
  have hnorm (a : G₁) (x : E) : ‖σ (inc a) x‖ = ‖x‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu]
  have hcont (x : E) : Continuous fun a : G₁ => σ (inc a) x :=
    hσ.comp ((continuous_harrisFactorInclusion n d).prodMk continuous_const)
  exact ⟨Langlands.Analysis.integratedIsometricAction μU (σ.comp inc) hnorm
    (fun x => (hcont x).aestronglyMeasurable) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport), fun _ => rfl⟩

/-- A trace witness for the product test uses the same operator as the compact average
followed by the distinguished-factor test. -/
theorem exists_factorTestOperators_of_hasTrace_productTest
    (hu : ∀ (g : G₀) v w, ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (f : C_c(G₁, ℂ)) {χ : Kc → ℂ} (hχ : Continuous χ) {t : ℂ}
    (ht : HasTrace σ (harrisUnitaryProductHaar μU ν) (harrisUnitaryProductTest f hχ) 1 t) :
    ∃ Y Z : E →L[ℂ] E, IsTraceClass Z ∧ operatorTrace Z = t ∧
      (∀ x, Y x = ∫ a : G₁, f a • σ (inc a) x ∂μU) ∧
      (∀ x, Z x = Y (∫ c : Kc, χ c • σ c x ∂ν)) := by
  obtain ⟨Y, hY⟩ := exists_harrisUnitaryFactorTestOperator hσ μU hu f
  obtain ⟨Z, htc, htr, hZ⟩ := ht
  refine ⟨Y, Z, htc, htr, hY, fun x => ?_⟩
  simpa only [one_apply_eq_self, integral_harrisUnitaryProductTest hσ μU ν f hχ, ← hY] using (hZ x).2

end Measure

end Langlands.Shimura

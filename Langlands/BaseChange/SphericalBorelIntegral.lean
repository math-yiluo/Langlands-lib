import Langlands.BaseChange.SatakeBlockConstantTerm

/-! # Evaluation of general linear spherical tests on the Borel factors -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange

open Correspondence GeneralLinear RankinSelberg Unramified TwistedVanDijk

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) {r : ℕ}

local notation "B" => borelShape r
local notation "T" => PadicField.canonicalTopologicalData F
local notation "G" => GeneralLinear (r + 1) F.Carrier
local notation "M" => BlockShape.Levi (borelShape r) F.Carrier
local notation "U" => BlockShape.unipotentSubgroup (borelShape r) F.Carrier
local notation "K" => integralGL F.Carrier (r + 1)

/-- The Borel weight in the integral giving a general linear Satake value. -/
def sphericalBorelWeight (z : Fin (r + 1) → ℂˣ) (m : M) : ℂ :=
  ((T).leviHalfModulus B m : ℂ) *
    ∏ i : Fin (r + 1), (character F (z i) (GeneralLinear.determinant (m i)) : ℂ)

theorem sphericalPrincipalSeriesSection_parabolicProduct (z : Fin (r + 1) → ℂˣ)
    (x : M × U) :
    sphericalPrincipalSeriesSection F z (parabolicProduct B x).val =
      sphericalBorelWeight F z x.1 := by
  rw [sphericalPrincipalSeriesSection_borel, (T).parabolicHalfModulus_apply,
    leviProjection_parabolicProduct]
  rfl

/-- Pulling a spherical test times its normalized spherical section back to the Borel factors
preserves its integral after the compact Iwasawa factor is integrated with mass one. -/
theorem sphericalBorelIntegral (z : Fin (r + 1) → ℂˣ)
    (ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter F r (Eigenvalues.ofTuple z) ω) (f : SphericalHeckeAlgebra F r) :
    let μM := orbitalDescentLeviHaar F.Carrier B
    let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
    Integrable (fun x : M × U => f (parabolicProduct B x).val * sphericalBorelWeight F z x.1)
      (μM.prod μU) ∧
      ω f = ∫ m : M, (∫ u : U, f (parabolicProduct B (m, u)).val ∂μU) *
        sphericalBorelWeight F z m ∂μM := by
  let μM := orbitalDescentLeviHaar F.Carrier B
  let μU := orbitalDescentRadicalHaar (E := F.Carrier) B
  let μK := standardCompactHaar F.Carrier (r + 1)
  let : μM.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure F.Carrier B
  let : μU.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure B
  let : μK.IsHaarMeasure := isHaarMeasure_standardCompactHaar F.Carrier (r + 1)
  let : IsProbabilityMeasure μK := isProbabilityMeasure_standardCompactHaar F.Carrier (r + 1)
  let μ := μM.prod μU
  let : SigmaFinite μ := inferInstanceAs (SigmaFinite (μM.prod μU))
  let s (x : (M × U) × K) : G := (parabolicProduct B x.1).val * x.2.val
  let g (x : G) : ℂ := f x * sphericalPrincipalSeriesSection F z x
  let gB (x : M × U) : ℂ := f (parabolicProduct B x).val * sphericalBorelWeight F z x.1
  have hs : Measurable s :=
    ((continuous_subtype_val.comp ((continuous_parabolicProduct B).comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hK : sphericalHaar F r (K : Set G) = 1 := by
    rw [← sphericalOpenSubgroup_eq_integralGL]
    exact sphericalHaar_self F r
  have hMap : sphericalHaar F r = (μ.prod μK).map s :=
    iwasawa_measure_eq B (sphericalHaar F r) μM μU μK hK
      (orbitalDescentLeviHaar_integral F.Carrier B) (orbitalDescentRadicalHaar_integral B)
  have hCalc (x : (M × U) × K) : g (s x) = gB x.1 := by
    have hq : x.2.val ∈ (sphericalOpenSubgroup F r).toSubgroup := by
      rw [sphericalOpenSubgroup_eq_integralGL]
      exact x.2.property
    let q : sphericalOpenSubgroup F r := ⟨x.2.val, hq⟩
    change f ((parabolicProduct B x.1).val * q.val) *
      sphericalPrincipalSeriesSection F z ((parabolicProduct B x.1).val * q.val) = _
    rw [Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f q,
      sphericalPrincipalSeriesSection_rightInvariant F z _ q,
      sphericalPrincipalSeriesSection_parabolicProduct F]
  have hgMap : Integrable g ((μ.prod μK).map s) :=
    hMap ▸ integrable_mul_sphericalPrincipalSeriesSection F z f
  have hComp : Integrable (g ∘ s) (μ.prod μK) := hgMap.comp_measurable hs
  have hInt : Integrable gB μ := by
    obtain ⟨q, hq⟩ := hComp.prod_left_ae.exists
    exact hq.congr (ae_of_all _ fun x => hCalc (x, q))
  refine ⟨hInt, ?_⟩
  calc
    ω f = ∫ x, g x ∂(sphericalHaar F r) :=
      satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F z ω hω f
    _ = ∫ x : (M × U) × K, (g ∘ s) x ∂(μ.prod μK) := by
      rw [hMap, integral_map hs.aemeasurable hgMap.aestronglyMeasurable]
      rfl
    _ = ∫ x : M × U, gB x ∂μ := by
      rw [integral_prod _ hComp]
      simp only [Function.comp_apply, hCalc, integral_const, probReal_univ, one_smul]
    _ = _ := by
      rw [integral_prod _ hInt]
      simp only [gB, integral_mul_const]
      rfl

end Langlands.BaseChange

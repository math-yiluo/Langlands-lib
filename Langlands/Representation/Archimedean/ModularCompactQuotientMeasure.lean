import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Representation.Archimedean.ModularIwasawaAveraging

/-!
# Modular change of variables in a compact factorization

For a closed subgroup \(H\) and a compact subgroup \(K\) with \(G=HK\), the
modular weight records the modular character of the \(H\)-factor. Integrating a
function with this left covariance over \(K\) transforms by the ambient modular
character under right translation.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.HarishChandraSchwartz Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

section Weight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} [LocallyCompactSpace H] (hHK : IsIwasawaPair H K)

/-- The square of the Iwasawa weight for the subgroup modular character. -/
def iwasawaModularFactor (g : G) : ℝ≥0∞ :=
  ENNReal.ofReal (modularIwasawaWeight hHK g ^ 2)

theorem continuous_iwasawaModularFactor (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G)) :
    Continuous (iwasawaModularFactor hHK) :=
  ENNReal.continuous_ofReal.comp ((continuous_modularIwasawaWeight (hPK := hHK) hH hK).pow 2)

theorem iwasawaModularFactor_mul (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
    (h : H) (k : K) :
    iwasawaModularFactor hHK ((h : G) * k) = (modularCharacter h : ℝ≥0∞) := by
  have hδ (x : H) (hx : (x : G) ∈ K) :
      (modularCharacter (G := H)).toHomUnits x = 1 :=
    Units.ext (modularCharacter_eq_one_of_mem_compact_intersection hH hK x hx)
  unfold iwasawaModularFactor modularIwasawaWeight
  rw [iwasawaWeight_mul hδ h.property k.property, ← NNReal.coe_pow, NNReal.sq_sqrt,
    MonoidHom.coe_toHomUnits, ENNReal.ofReal_coe_nnreal]

theorem iwasawaModularFactor_mul_left (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
    (h : H) (g : G) :
    iwasawaModularFactor hHK ((h : G) * g) =
      (modularCharacter h : ℝ≥0∞) * iwasawaModularFactor hHK g := by
  obtain ⟨x, hx, k, hk, rfl⟩ := hHK g
  let a : H := ⟨x, hx⟩
  let b : K := ⟨k, hk⟩
  change iwasawaModularFactor hHK ((h : G) * ((a : G) * b)) =
    (modularCharacter h : ℝ≥0∞) * iwasawaModularFactor hHK ((a : G) * b)
  rw [← mul_assoc, ← Subgroup.coe_mul, iwasawaModularFactor_mul hHK hH hK (h * a) b,
    iwasawaModularFactor_mul hHK hH hK a b, map_mul, ENNReal.coe_mul]

end Weight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H K : Subgroup G}

/-- Compact integration of a nonnegative function with left modular covariance transforms
under right multiplication by the ambient modular character. -/
theorem lintegral_compact_mul_right_of_modularCovariance
    [LocallyCompactSpace H] (hHK : IsIwasawaPair H K)
    (hH : IsClosed (H : Set G)) (hK : IsCompact (K : Set G))
    (μK : Measure K) [IsHaarMeasure μK] {φ : G → ℝ≥0∞} (hφ : Measurable φ)
    (hcov : ∀ (h : H) (g : G), φ ((h : G) * g) = (modularCharacter h : ℝ≥0∞) * φ g)
    (y : G) :
    (∫⁻ k : K, φ ((k : G) * y) ∂μK) =
      (modularCharacter y : ℝ≥0∞) * (∫⁻ k : K, φ k ∂μK) := by
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : BorelSpace H := inferInstanceAs (BorelSpace (H : Set G))
  have : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))
  let μG : Measure G := haar
  let μH : Measure H := haar
  let δ : H → ℝ≥0∞ := fun h => modularCharacter h
  have hδ : Measurable δ :=
    (ENNReal.continuous_coe.comp Langlands.Haar.continuous_modularCharacter_of_locallyCompact).measurable
  let mulHK : H × K → G := fun z => (z.1 : G) * z.2
  have hm : Measurable mulHK :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  obtain ⟨c, hc, hfac⟩ := Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod
    μG H hH K hK hHK μH μK
  have hfac' : μG = c • Measure.map mulHK (μH.prod μK) := hfac
  have hfactor {ρ ψ : G → ℝ≥0∞} (hρ : IsNormalizingFunction H μH.inv ρ) (hψ : Measurable ψ)
      (hψcov : ∀ (h : H) (g : G), ψ ((h : G) * g) = δ h * ψ g) :
      (∫⁻ g, ρ g * ψ g ∂μG) = (c : ℝ≥0∞) * (∫⁻ k : K, ψ k ∂μK) := by
    have hprod : Measurable (fun g => ρ g * ψ g) := hρ.measurable.mul hψ
    rw [hfac', lintegral_smul_measure, lintegral_map hprod hm,
      lintegral_prod_symm' (fun z : H × K => ρ (mulHK z) * ψ (mulHK z)) (hprod.comp hm),
      ENNReal.smul_def]
    congr 1
    refine lintegral_congr fun k => ?_
    simp only [mulHK]
    simp_rw [hψcov, ← mul_assoc]
    have hρk : Measurable (fun h : H => ρ ((h : G) * k)) :=
      hρ.measurable.comp ((measurable_mul_const (k : G)).comp measurable_subtype_coe)
    rw [lintegral_mul_const _ (hρk.fun_mul hδ)]
    have hInv : μH.inv = μH.withDensity δ := (Langlands.Haar.haarInversionDensity H μH).1
    have hnorm := hρ.lintegral_eq_one (k : G)
    rw [hInv, lintegral_withDensity_eq_lintegral_mul μH hδ hρk] at hnorm
    have hnorm' : ∫⁻ h : H, ρ ((h : G) * k) * δ h ∂μH = 1 := by
      simpa only [Pi.mul_apply, mul_comm (δ _)] using hnorm
    rw [hnorm', one_mul]
  obtain ⟨ρ₀, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH μH.inv
  let ρ : G → ℝ≥0∞ := fun g => ρ₀ g
  let ρ' : G → ℝ≥0∞ := fun g => ρ (g * y⁻¹)
  have hρ' : IsNormalizingFunction H μH.inv ρ' :=
    ⟨hρ.measurable.comp (measurable_mul_const _),
      fun g => by simpa only [ρ', ρ, mul_assoc] using hρ.lintegral_eq_one (g * y⁻¹)⟩
  have hψ := hφ.comp (measurable_mul_const y)
  have hψcov (h : H) (g : G) : φ (((h : G) * g) * y) = δ h * φ (g * y) := by
    rw [mul_assoc, hcov]
  have hc₀ : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  apply (ENNReal.mul_right_inj hc₀ ENNReal.coe_ne_top).mp
  calc
    _ = ∫⁻ g, ρ g * φ (g * y) ∂μG := (hfactor hρ hψ hψcov).symm
    _ = ∫⁻ g, (ρ' g * φ g) ∂(μG.map (· * y)) := by
      have hprod : Measurable (fun g => ρ' g * φ g) := hρ'.measurable.mul hφ
      rw [lintegral_map hprod (measurable_mul_const y)]
      simp only [ρ', mul_inv_cancel_right]
    _ = _ := by
      rw [map_right_mul_eq_modularCharacterFun_smul μG y, lintegral_smul_measure, hfactor hρ' hφ hcov]
      change (modularCharacter y : ℝ≥0∞) * ((c : ℝ≥0∞) * _) = _
      rw [mul_left_comm]

end Langlands.Archimedean

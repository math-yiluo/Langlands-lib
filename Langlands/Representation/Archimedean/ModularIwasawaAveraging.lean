import Langlands.Analysis.Local.ModularQuotientAveraging
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture

/-! # Integration of modular-covariant functions in an Iwasawa factorization -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Archimedean

open Langlands.HarishChandraSchwartz Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P K : Subgroup G} {hPK : IsIwasawaPair P K}

/-- In a factorization by a closed subgroup and a compact subgroup,
the scalar weight of a continuous character is continuous. -/
theorem continuous_iwasawaWeight_of_isCompact (hP : IsClosed (P : Set G))
    (hK : IsCompact (K : Set G)) {δ : P →* ℝ≥0ˣ}
    (hδ : ∀ p : P, (p : G) ∈ K → δ p = 1)
    (hδcont : Continuous fun p : P => (δ p : ℝ≥0)) :
    Continuous (iwasawaWeight hPK δ) := by
  let m : P × K → G := fun x => (x.1 : G) * (x.2 : G)
  have hm : Function.Surjective m := by
    rintro g
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  have hproper := isProperMap_mul_subgroups hP hK
  apply (hproper.isClosedMap.isQuotientMap hproper.continuous hm).continuous_iff.mpr
  have hc : Continuous fun x : P × K => (NNReal.sqrt (δ x.1 : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp hδcont)).comp continuous_fst
  exact hc.congr fun x => (iwasawaWeight_mul hδ x.1.property x.2.property).symm

variable [LocallyCompactSpace P]

local notation "δ" => (modularCharacter (G := P)).toHomUnits

/-- The square-root modular weight of the chosen `P`-factor. -/
def modularIwasawaWeight (hPK : IsIwasawaPair P K) : G → ℝ :=
  iwasawaWeight hPK δ

local notation "w" => modularIwasawaWeight hPK

private theorem ofReal_iwasawaWeight_sq (g : G) :
    ENNReal.ofReal (w g ^ 2) = (modularCharacter (iwasawaFactor hPK g) : ℝ≥0∞) := by
  unfold modularIwasawaWeight iwasawaWeight
  rw [← NNReal.coe_pow, NNReal.sq_sqrt, MonoidHom.coe_toHomUnits, ENNReal.ofReal_coe_nnreal]

/-- The subgroup modular character is trivial on its intersection with
a compact subgroup of the ambient group. -/
theorem modularCharacter_eq_one_of_mem_compact_intersection
    (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G)) (p : P) (hp : p.val ∈ K) :
    modularCharacter p = 1 := by
  let S : Subgroup G := P ⊓ K
  let : CompactSpace S := isCompact_iff_compactSpace.mp (hK.inter_left hP)
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let q : S := ⟨p.val, p.property, hp⟩
  let δS : S →* ℝ≥0 := (modularCharacter (G := P)).comp (Subgroup.inclusion inf_le_left)
  let u : S → ℝ := fun s => δS s
  have hu : Continuous u := NNReal.continuous_coe.comp <|
    Langlands.Haar.continuous_modularCharacter_of_locallyCompact.comp
      (subgroupInclusionHom (show S ≤ P from inf_le_left)).continuous
  have hu1 : u 1 = 1 := by simp only [u, map_one, NNReal.coe_one]
  have hpos : 0 < ∫ s, u s ∂(normalizedHaar S) :=
    hu.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun s => NNReal.coe_nonneg _) (by rw [hu1]; exact one_ne_zero)
  have hmul (s : S) : u (q * s) = u q * u s := by
    simp only [u, map_mul, NNReal.coe_mul]
  have he : u q * (∫ s, u s ∂(normalizedHaar S)) = ∫ s, u s ∂(normalizedHaar S) := by
    rw [← integral_const_mul]
    simpa only [hmul] using integral_mul_left_eq_self (μ := normalizedHaar S) u q
  have hq : u q = 1 := mul_right_cancel₀ hpos.ne' (he.trans (one_mul _).symm)
  exact NNReal.coe_injective hq

theorem continuous_modularIwasawaWeight (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G)) :
    Continuous w :=
  continuous_iwasawaWeight_of_isCompact hP hK
    (fun p hp => Units.ext (modularCharacter_eq_one_of_mem_compact_intersection hP hK p hp))
    Langlands.Haar.continuous_modularCharacter_of_locallyCompact

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  (μP : Measure P) [μP.IsHaarMeasure]

local notation "ν" => normalizedHaar K

/-- With a fiber normalizer, integrating any nonnegative modular-covariant
function on the ambient group is proportional to its compact average.
The constant is the weighted ambient integral of the squared Iwasawa weight. -/
theorem lintegral_eq_mul_compactAverage_of_modularEquivariance
    (hP : IsClosed (P : Set G)) {φ ρ : G → ℝ≥0∞} (hφ : Measurable φ)
    (hMod : ∀ (p : P) (g : G), φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g)
    (hρ : IsNormalizingFunction P μP.inv ρ) :
    (∫⁻ g, ρ g * φ g ∂μG) =
      (∫⁻ g, ρ g * ENNReal.ofReal (w g ^ 2) ∂μG) * (∫⁻ k : K, φ k.val ∂ν) := by
  have hw : Continuous w :=
    continuous_modularIwasawaWeight hP (isCompact_iff_compactSpace.mpr inferInstance)
  have hval : Measurable (fun k : K => k.val) := continuous_subtype_val.measurable
  have hF : Measurable fun x : K × G => ρ x.2 * φ (x.2 * x.1.val) :=
    (hρ.measurable.comp measurable_snd).mul (hφ.comp (measurable_snd.mul (hval.comp measurable_fst)))
  have hav (x : G) : (∫⁻ k : K, φ (x * k.val) ∂ν) =
      ENNReal.ofReal (w x ^ 2) * (∫⁻ k : K, φ k.val ∂ν) := by
    rw [ofReal_iwasawaWeight_sq]
    obtain ⟨k, hk, hx⟩ := exists_iwasawaFactor hPK x
    let a : K := ⟨k, hk⟩
    have he (j : K) : φ (x * j.val) =
        (modularCharacter (iwasawaFactor hPK x) : ℝ≥0∞) * φ ((a * j : K) : G) := by
      rw [show x * j.val = (iwasawaFactor hPK x).val * ((a * j : K) : G) from
        calc
          x * j.val = ((iwasawaFactor hPK x).val * k) * j.val := congrArg (· * j.val) hx
          _ = (iwasawaFactor hPK x).val * ((a * j : K) : G) := mul_assoc _ _ _]
      exact hMod _ _
    simp_rw [he]
    have hmeas : Measurable (fun j : K => φ ((a * j : K) : G)) :=
      hφ.comp (hval.comp (measurable_const_mul a))
    rw [lintegral_const_mul _ hmeas]
    rw [lintegral_mul_left_eq_self (fun j : K => φ j.val) a]
  calc
    _ = ∫⁻ k : K, ∫⁻ g, ρ g * φ (g * k.val) ∂μG ∂ν := by
      simp_rw [lintegral_modularEquivariant_mul_right P μG μP hφ hMod hρ]
      simp
    _ = ∫⁻ g, ∫⁻ k : K, ρ g * φ (g * k.val) ∂ν ∂μG :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ g, (ρ g * ENNReal.ofReal (w g ^ 2)) * (∫⁻ k : K, φ k.val ∂ν) ∂μG := by
      refine lintegral_congr fun g => ?_
      have hmeas : Measurable (fun k : K => φ (g * k.val)) :=
        hφ.comp ((measurable_const_mul g).comp hval)
      rw [lintegral_const_mul _ hmeas, hav, mul_assoc]
    _ = _ := lintegral_mul_const _ (hρ.measurable.mul
      (ENNReal.continuous_ofReal.comp (hw.pow 2)).measurable)

end Langlands.Archimedean

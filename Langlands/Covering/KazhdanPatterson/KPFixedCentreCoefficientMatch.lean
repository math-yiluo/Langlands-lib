import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedCoefficient

/-! # Matching normalized coefficients at every regular power -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  centralQuotientMeasurableSpace centralQuotientBorelSpace

/-- The factor for the genuine coefficient when the ordinary coefficient
has elliptic average equal to the conjugate character. -/
def kpCoefficientScale (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) (c : ℤ) : ℂ :=
  (kpCharacterLiftConstant F r n c : ℂ) / n

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear r F) W} {ω : Fˣ →* ℂˣ}
local notation "G" => GeneralLinear r F
local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (σ)
local notation "Q" => E ⧸ Subgroup.center E
local notation "P" => G ⧸ Subgroup.center G
local notation "sLift" => kpTwistedStarMap hn K H c

local notation "t" => kpCoefficientScale F r n c

theorem kpCoefficientScale_cancel (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] (c : ℤ) :
    kpCoefficientScale F r n c * (kpCharacterLiftConstant F r n c : ℂ)⁻¹ * n = 1 := by
  have hc := Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold kpCoefficientScale
  field_simp

omit [CharZero F] in
theorem HasVanishingNonEllipticCoverOrbitalIntegrals.smul
    {A : Type} [CommGroup A] {L : CentralTwoCocycle G A} {u : L.Extension → ℂ}
    (h : HasVanishingNonEllipticCoverOrbitalIntegrals L u) (z : ℂ) :
    HasVanishingNonEllipticCoverOrbitalIntegrals L (z • u) := by
  intro δ hreg hnell hgood ν hν hinv
  have he := h δ hreg hnell hgood ν hν hinv
  unfold coverOrbitalIntegral at he ⊢
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, he, mul_zero]

/-- Normalized coefficients match after scaling the genuine coefficient and
using projected Haar measure on the ordinary central quotient. -/
theorem IsKPCharacterLift.orbital_of_coefficients (h : IsKPCharacterLift hn K H c D ε ρ π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (σ) (diagonalUnits s, diagonalUnits u) = torusPairing H c s u)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    (hπ : IsSquareIntegrable π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel _
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsSquareIntegrableModCenter ρ μ →
    ∀ {f : G → ℂ} {u : E → ℂ}, IsKPNormalizedCoefficient (μ.map (kpCentralQuotientProjection σ)) π f →
      IsKPNormalizedCoefficient μ ρ u → ∀ x : G, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f (t • u) x (sLift x) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ hρ f u hf hu
  have : (μ.map (kpCentralQuotientProjection σ)).IsHaarMeasure :=
    isHaarMeasure_map_kpCentralQuotientProjection σ D hn (fun a => Subtype.ext a.property) μ
  obtain ⟨ha,hz⟩ := IsKPNormalizedCoefficient.coverOrbits σ D hr hn ε μ ρ hρ h.2.1 u hu
  exact h.orbital_of_averages hζ hr hH hdiag hω htr (hf.continuous hπ.isAdmissible)
    (continuous_const.smul (hu.continuous hρ.1)) (hf.vanishing hr hπ) (hz.smul t)
    μ hρ.1 hπ.isAdmissible 1 (t * 1) (by rw [mul_one, kpCoefficientScale_cancel])
    (hf.average hr hπ h.2.2.1) (ha.smul t)

/-- Existence of a matching pair with specified coefficient normalizations. -/
theorem IsKPCharacterLift.exists_matchingCoefficients (h : IsKPCharacterLift hn K H c D ε ρ π)
    (hζ : (primitiveRoots n F).Nonempty) (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ s u : Fin r → Fˣ, (σ) (diagonalUnits s, diagonalUnits u) = torusPairing H c s u)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (htr : ∀ z : rootsOfUnity n F, ω z = 1)
    (hπ : IsSquareIntegrable π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel _
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsSquareIntegrableModCenter ρ μ →
    ∃ (f : G → ℂ) (u : E → ℂ), IsKPNormalizedCoefficient (μ.map (kpCentralQuotientProjection σ)) π f ∧
      IsKPNormalizedCoefficient μ ρ u ∧ ∀ x : G, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f (t • u) x (sLift x) := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ hρ
  have : (μ.map (kpCentralQuotientProjection σ)).IsHaarMeasure :=
    isHaarMeasure_map_kpCentralQuotientProjection σ D hn (fun a => Subtype.ext a.property) μ
  obtain ⟨f,hf⟩ := exists_kpNormalizedCoefficient (μ.map (kpCentralQuotientProjection σ)) hπ h.2.2.1
  obtain ⟨u,hu⟩ := exists_kpNormalizedCoverCoefficient σ D hn μ ρ hρ h.1
  exact ⟨f,u,hf,hu,h.orbital_of_coefficients hζ hr hH hdiag hω htr hπ μ hρ hf hu⟩

end Langlands.KazhdanPatterson

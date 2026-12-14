import Langlands.BaseChange.CyclicRankOneSliceReference
import Langlands.BaseChange.CyclicInductionGermExistence
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.BaseChange.RegularCentralizer
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Weighted orbital integrals of full order slices at integral slope -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Hecke MeasureTheory ValuativeRel Correspondence
open PadicField.TopologicalData QuotientIntegration RotationCosetTables Unramified
open JacquetLanglands TraceFormula

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "U" => E.canonicalTopologicalData

variable [Algebra K L] [IsScalarTower (Padic p) K L] [FiniteDimensional K L] [IsGalois K L]

private theorem full_expansion [MeasurableSpace K] [BorelSpace K]
    (he : (T).ramificationIndex = (U).ramificationIndex)
    (κ : Kˣ →* Circle) (hκ : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup K L)
    {d : ℕ} (hd : Module.finrank K L = d) (hd' : 0 < d)
    {π : 𝒪[K]} (hπ : Irreducible π) (μF : Measure K) [μF.IsAddHaarMeasure]
    (hμF : μF.real (𝒪[K] : Set K) = 1) (μ : Measure (GeneralLinear d K)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact K d) = 1) (k : ℕ) (c : Kˣ) (hc : (T).ord (c : K) = -(k : ℤ))
    (γ : GeneralLinear d K) (hγ : IsRegularSemisimple γ) (hs : γ ∈ compactSlopeSet d c 1)
    (τ : Measure (glCentralizer γ)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ))) (hν : IsCompatible (glCentralizer γ) μ τ ν) :
    ∃ germs, IsCyclicCompactGermExpansion.{u,u} F (show 1 * (d * 1) = d by simp)
      hd' Nat.one_pos hπ κ μ γ ν k c germs := by
  subst d
  exact cyclicCompactGermAtRank F E he κ hκ hker hd' (s := 1) (b := 1) (by simp)
    hπ μF hμF μ hμ k (by simp) c hc γ hγ hs τ ν hν

local notation "G" m => GeneralLinear (m + 1) K

private theorem spherical_mass (F : PadicField.{u} p) (m : ℕ) :
    sphericalHaar F m (standardMaximalCompact F.Carrier (m + 1)) = 1 := by
  rw [← coe_sphericalOpenSubgroup]
  exact sphericalHaar_self F m

set_option maxHeartbeats 1500000 in
private theorem orbital_of_compatible
    (he : (T).ramificationIndex = (U).ramificationIndex)
    (κ : Kˣ →* Circle) (hκ : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup K L)
    {m : ℕ} (hd : Module.finrank K L = m + 1) {π : 𝒪[K]} (hπ : Irreducible π)
    (k : ℕ) (c a : Kˣ) (hc : (T).ord (c : K) = -(k : ℤ))
    (ha : (T).ord (a : K) = ((k * (m + 1) : ℕ) : ℤ))
    (γ : G m) (hγ : IsRegularSemisimple γ) (hs : γ ∈ compactSlopeSet (m + 1) c 1)
    (τ : Measure (glCentralizer γ)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) (sphericalHaar F m) τ ν) :
    kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest (cyclicFullShape m) a) =
      (-1 : ℂ) ^ ((m : ℤ) * k) *
      cyclicInducedSlopeScalingFactor (m + 1) 1 (T).residueCardinality (k * (m + 1)) *
      kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ (cyclicFullShape m) ((k : ℤ) * (m + 1 : ℕ))) := by
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace L := borel _
  let : BorelSpace L := ⟨rfl⟩
  obtain ⟨μF, _, hμF⟩ := exists_cyclicGermAddHaar F
  obtain ⟨μE, _, hμE⟩ := exists_cyclicGermAddHaar E
  obtain ⟨π', hπ'⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨germs, hG⟩ := full_expansion F E he κ hκ hker hd (Nat.succ_pos m) hπ μF hμF
    (sphericalHaar F m) (spherical_mass F m) k c hc γ hγ hs τ ν hν
  obtain ⟨γ', ν', c', a', germs', hc', ha', hG', ht, ht'⟩ := cyclicRankOneSliceReference E hπ'
    (sphericalHaar E 0) (spherical_mass E 0) k
  have hq := (T).residueCardinality_eq_pow_finrank (U) he
  have hk := kappa_eq_one_iff_dvd_order F E κ he hker
  rw [hd] at hk hq
  exact cyclicFullOrderSlice F E m hq hπ hπ' κ hκ hk μF μE hμF hμE (sphericalHaar F m)
    (sphericalHaar E 0) (spherical_mass F m) (spherical_mass E 0) γ ν γ' ν' k c a c' a'
    hc hc' ha ha' germs germs' hG hG' 1 one_ne_zero ht ht'

/-- The order slice at nonnegative integral slope for a character with norm kernel
from an unramified Galois extension of degree equal to the ambient rank. -/
def CyclicIntegralSlopeOrbital (F E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier]
    [IsGalois F.Carrier E.Carrier] : Prop :=
  (T).ramificationIndex = (U).ramificationIndex →
  ∀ (κ : Kˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup K L →
    ∀ (m : ℕ), Module.finrank K L = m + 1 → ∀ {π : 𝒪[K]} (hπ : Irreducible π)
      (k : ℕ) (c a : Kˣ), (T).ord (c : K) = -(k : ℤ) →
      (T).ord (a : K) = ((k * (m + 1) : ℕ) : ℤ) →
      ∀ γ : G m, IsRegularSemisimple γ → γ ∈ compactSlopeSet (m + 1) c 1 →
      ∀ ν : Measure (LeftQuotient (glCentralizer γ)), ν.Regular →
      (∀ g, MeasurePreserving (rightTranslate (glCentralizer γ) g) ν ν) →
      kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest (cyclicFullShape m) a) =
        (-1 : ℂ) ^ ((m : ℤ) * k) *
        cyclicInducedSlopeScalingFactor (m + 1) 1 (T).residueCardinality (k * (m + 1)) *
        kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ (cyclicFullShape m) ((k : ℤ) * (m + 1 : ℕ)))

set_option maxHeartbeats 1500000 in
theorem cyclicIntegralSlopeOrbital : CyclicIntegralSlopeOrbital F E := by
  intro he κ hκ hker m hd π hπ k c a hc ha γ hγ hs ν hν hinv
  by_cases hz : ν = 0
  · subst ν
    simp [kappaOrbitalIntegral, weightedOrbitalIntegral]
  let C := glCentralizer γ
  have hC : IsClosed (C : Set (G m)) := by
    unfold C
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let τ : Measure C := Measure.haar
  let : τ.IsHaarMeasure := inferInstance
  let : τ.IsMulRightInvariant := ⟨fun x => by
    have h : (· * x) = (x * ·) := funext fun y => glCentralizer_mul_comm hγ y x
    rw [h, map_mul_left_eq_self]⟩
  let : τ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let μ := sphericalHaar F m
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant K (m + 1) μ
  obtain ⟨ν₀, h₀⟩ := compatibleMeasureExists C hC μ τ
  have h := orbital_of_compatible F E he κ hκ hker hd hπ k c a hc ha γ hγ hs τ ν₀ h₀
  let : ν₀.Regular := h₀.regular
  obtain ⟨t, ht, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient C hC τ ν ν₀
    hz h₀.nonzero hinv h₀.right_invariant
  unfold kappaOrbitalIntegral at h ⊢
  split
  · rename_i htriv
    simp only [dite_eq_left htriv] at h
    unfold weightedOrbitalIntegral at h ⊢
    simp only [integral_smul_measure, ENNReal.toReal_ofReal ht.le, Complex.real_smul]
    rw [h, mul_left_comm]
  · simp

end Langlands.BaseChange

import Langlands.Representation.Shahidi.AdjacentForwardFactor
import Langlands.Representation.Shahidi.EqualRankExchangeQuotient

/-! # Adjacent principal masses and uniform normalization -/
noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
open LocalFactor.PadicAbelian MeasureTheory QuotientIntegration RankinSelberg Whittaker
open scoped NNReal _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "abv" => normalizedAbsoluteValue T
local notation "G[" d "]" => GeneralLinear d F.Carrier
local notation "U[" d "]" => upperUnipotent d F.Carrier
local notation "Q[" d "]" => LeftQuotient (upperUnipotent d F.Carrier)
local notation "K[" d "," j "]" => Conductor.principalLevelOpenSubgroup F.Carrier d j
local notation "O[" d "," l "]" => standardKirillovOrbit F d l
local notation "J[" d "," l "]" => standardKirillovLevel F d l
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier)
local notation "η[" d "]" => rectangularExchangePivotHaar F d μ
open RankinSelberg.LastRowReduction
local notation "D[" d "]" => equalRankExchangeUnipotentHaar F μ d
local notation "M[" d "]" => unipotentQuotientHaar F.Carrier d

include ψ in
private theorem rankOneOrbit (j : ℕ) (hj : 0 < j) :
    0 < (D[0]).real Set.univ ∧
    (M[0]).real (O[1,j]) = ((D[0]).real Set.univ)⁻¹ * equalRankPrincipalScalarMass F μ j := by
  let : (η[0]).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F μ 0
  let : (η[0]).Regular := equalRankExchangeHaar_regular F μ 0
  let : LocallyCompactSpace U[1] := UpperUnipotent.locallyCompactSpace
  obtain ⟨hp, hf, he⟩ := orbit_measure U[1] UpperUnipotent.isClosed η[0] D[0]
    (K[0,j]) (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier 0 j) M[0]
    (equalRankExchangeUnipotentHaar_compatible F μ 0) 1
  have hu : {g : U[1] | g.val ∈ K[0,j]} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    rw [Subsingleton.elim g 1]
    exact one_mem (K[0,j])
  simp only [inv_one, one_mul, mul_one, hu] at hp hf he
  refine ⟨ENNReal.toReal_pos hp.ne' hf.ne, ?_⟩
  have hm : (η[0]).real (K[0,j] : Set G[1]) = equalRankPrincipalScalarMass F μ j := by
    have h := equalRankPrincipalLevel_measureReal F 0 ψ μ hj
    simp only [rectangularLatticeVolume, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.zero_add, pow_one] at h
    exact_mod_cast h
  rw [← hm]
  simpa only [standardKirillovOrbit, standardKirillovLevel, compactOpenQuotientOrbit,
    ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def] using congrArg ENNReal.toReal he

set_option maxHeartbeats 3200000 in
/-- The rank-one pivot has a trivial predecessor and a trivial maximal
unipotent. Its last-row test already determines the entire principal level. -/
theorem hasAdjacentForwardFactor_zero (ν₀ : Measure Q[0]) (hν₀ : ν₀.real Set.univ = 1) :
    HasAdjacentForwardFactor F 0 ψ μ M[0] ν₀ ((D[0]).real Set.univ)⁻¹ := by
  refine ⟨inv_pos.mpr (rankOneOrbit F ψ μ 1 Nat.one_pos).1,
    fun j hj W W' hW hW' l a b ha hb _ s => ?_⟩
  have ha₁ : W.val 1 = a := by simpa only [map_one] using ha 1 (one_mem _)
  have hb₁ : W'.val 1 = b := by simpa only [map_one] using hb 1 (one_mem _)
  let B := equalRankPrincipalScalarMass F μ j
  let Φ := equalRankNormalizedLastRowTest F μ 0 j
  have ht (g : G[1]) : Φ (lastRow g) = (B : ℂ)⁻¹ *
      (lastRow '' (K[0,j] : Set G[1])).indicator (fun _ => (1 : ℂ)) (lastRow g) := by
    change ((B ^ 1 : ℝ) : ℂ)⁻¹ * equalRankLastRowIndicator F 0 j (lastRow g) = _
    rw [pow_one, equalRankLastRowIndicator_eq_image F 0 hj]
  have he : equalRankIntegrand ψ abv W W' Φ s =
      (O[1,j]).indicator (fun _ => a * b * (B : ℂ)⁻¹) := by
    funext q
    by_cases hq : q ∈ O[1,j]
    · rw [Set.indicator_of_mem hq]
      obtain ⟨k, hk, rfl⟩ := hq
      have hd := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
        (equalRankPrincipalLevel_le_integral F 0 j hk)
      have hn : abv k.val.det = 1 := congrArg (fun z : NNRealˣ => (z.val : ℝ)) hd
      have hw : W.val k = a := by simpa only [one_mul, ha₁] using hW 1 ⟨k, hk⟩
      have hw' : W'.val k = b := by simpa only [one_mul, hb₁] using hW' 1 ⟨k, hk⟩
      have hr : lastRow k ∈ lastRow '' (K[0,j] : Set G[1]) := ⟨k, hk, rfl⟩
      change equalRankIntegrand ψ abv W W' Φ s (Quotient.mk _ k) = _
      rw [equalRankIntegrand_mk, hw, hw', ht, Set.indicator_of_mem hr, determinantWeight,
        hn, Complex.ofReal_one, Complex.one_cpow, mul_one, mul_one]
    · rw [Set.indicator_of_notMem hq]
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have hr : lastRow g ∉ lastRow '' (K[0,j] : Set G[1]) := by
        rintro ⟨k, hk, hkg⟩
        have e : k = g := by
          apply Units.ext
          ext i t
          rw [show i = Fin.last 0 by omega]
          exact congrFun hkg t
        exact hq ⟨k, hk, congrArg (Quotient.mk _) e⟩
      rw [equalRankIntegrand_mk, ht, Set.indicator_of_notMem hr, mul_zero, mul_zero, zero_mul]
  have ho : MeasurableSet (O[1,j]) := (isOpen_compactOpenQuotientOrbit U[1] (J[1,j])).measurableSet
  have hm := (equalRankExchangeUnipotentHaar_compatible F μ 0).compactOpenQuotientOrbit_mass
    (J[1,j]) (isCompact_standardKirillovLevel F 1 j)
  have h₀ : O[0,l] = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨g, trivial, rfl⟩
  constructor
  · rw [EqualRankConverges, he]
    exact (integrableOn_const hm.2.ne).integrable_indicator ho
  · have hn : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (equalRankPrincipalScalarMass_pos F μ j).ne'
    rw [equalRankIntegral, he, integral_indicator ho, setIntegral_const, Complex.real_smul,
      (rankOneOrbit F ψ μ j hj).2, h₀, hν₀, Complex.ofReal_one, Complex.ofReal_mul]
    change _ * (B : ℂ) * _ = _
    field_simp

/-- The smaller measure normalizes the standard pairing for every normalized
supercuspidal and gives a common positive forward factor against the JPSS measure. -/
def AdjacentNormalization (ν₀ : Measure Q[n]) (κ : ℝ) : Prop :=
  ν₀.IsOpenPosMeasure ∧ IsFiniteMeasureOnCompacts ν₀ ∧
  UniformStandardKirillovPairingNormalization.{uF, uV} F n ψ D[n] ν₀ ∧
  HasAdjacentForwardFactor F n ψ μ M[n] ν₀ κ

private theorem exists_adjacentNormalization_of_factor
    (ν₀ : Measure Q[n]) [ν₀.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν₀]
    (hr : ∀ a : G[n], MeasurePreserving (rightTranslate U[n] a) ν₀ ν₀)
    (κ : ℝ) (hκ : HasAdjacentForwardFactor F n ψ μ M[n] ν₀ κ) :
    ∃ (ν : Measure Q[n]) (k : ℝ), AdjacentNormalization.{uF, uV} F n ψ μ ν k := by
  obtain ⟨c, hc, h⟩ := exists_uniformStandardKirillovPairingNormalization.{uF, uV} F n ψ D[n] ν₀ hr
  let : NeZero c := ⟨hc.ne'⟩
  refine ⟨c • ν₀, κ / c, ?_, by infer_instance, h, hκ.smul F n ψ μ c hc⟩
  constructor
  intro S hS hS₀
  rw [Measure.smul_apply, show c • ν₀ S = (c : ENNReal) * ν₀ S from rfl]
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne') (hS.measure_pos ν₀ hS₀).ne'

set_option maxHeartbeats 3200000 in
theorem exists_adjacentNormalization (hψ : (T).additiveConductor ψ = 0) :
    ∃ (ν : Measure Q[n]) (k : ℝ), AdjacentNormalization.{uF, uV} F n ψ μ ν k := by
  cases n with
  | zero =>
    let x : Q[0] := Quotient.mk _ (1 : G[0])
    let ν := Measure.dirac x
    have hx (y : Q[0]) : y = x := by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep y
      rw [Subsingleton.elim g 1]
    let : ν.IsOpenPosMeasure := by
      constructor
      rintro S hS ⟨y, hy⟩
      rw [hx y] at hy
      rw [show ν = Measure.dirac x from rfl, Measure.dirac_apply_of_mem hy]
      exact one_ne_zero
    have hr (a : G[0]) : MeasurePreserving (rightTranslate U[0] a) ν ν := by
      have hm := (rightTranslate U[0] a).continuous.measurable
      exact ⟨hm, (Measure.map_dirac' hm x).trans (congrArg Measure.dirac (hx _))⟩
    exact exists_adjacentNormalization_of_factor F 0 ψ μ ν hr _
      (hasAdjacentForwardFactor_zero F ψ μ ν (by simp [ν]))
  | succ n =>
    have hν := equalRankExchangeUnipotentHaar_compatible F μ (n + 1)
    have hν₀ := equalRankExchangeUnipotentHaar_compatible F μ n
    let : (M[n]).Regular := hν₀.regular
    let : (M[n]).IsOpenPosMeasure := hν₀.isOpenPosMeasure
    obtain ⟨κ, hκ⟩ := exists_uniformPrincipalOrbitMass F μ n ψ D[n + 1] D[n] M[n + 1] M[n] hν hν₀
    exact exists_adjacentNormalization_of_factor F (n + 1) ψ μ M[n] hν₀.right_invariant κ
      (hasAdjacentForwardFactor_succ F n ψ μ hψ D[n + 1] D[n] M[n + 1] M[n] hν hν₀ κ hκ)

end Langlands.Shahidi

import Langlands.Representation.Shahidi.AdjacentExchangeAverage
import Langlands.Representation.Shahidi.EqualRankDualKirillov

/-! # The constant forward integral for a standard Kirillov test -/
noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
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

/-- The factor left by the normalized last-row reduction with a standard
Kirillov test. The two levels are allowed to differ. -/
def HasAdjacentForwardFactor (ν : Measure Q[n + 1]) (ν₀ : Measure Q[n]) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ (j : ℕ), 0 < j → ∀ (W : WhittakerFunctions ψ n) (W' : InverseWhittakerFunctions ψ n),
    (∀ (g : G[n + 1]) (k : K[n,j]), W.val (g * k.val) = W.val g) →
    (∀ (g : G[n + 1]) (k : K[n,j]), W'.val (g * k.val) = W'.val g) →
    ∀ (l : ℕ) (a b : ℂ),
    (∀ k ∈ J[n,l], W.val (rankInclusion 1 k) = a) →
    (∀ k ∈ J[n,l], W'.val (rankInclusion 1 k) = b) →
    (∀ g : G[n], (Quotient.mk _ g : Q[n]) ∉ O[n,l] → W'.val (rankInclusion 1 g) = 0) →
    ∀ s : ℂ, EqualRankConverges ψ abv ν W W' (equalRankNormalizedLastRowTest F μ n j) s ∧
      equalRankIntegral ψ abv ν W W' (equalRankNormalizedLastRowTest F μ n j) s =
        (κ : ℂ) * ((ν₀.real (O[n,l]) : ℂ) * (a * b))

theorem HasAdjacentForwardFactor.smul {ν : Measure Q[n + 1]} {ν₀ : Measure Q[n]} {κ : ℝ}
    (h : HasAdjacentForwardFactor F n ψ μ ν ν₀ κ) (c : NNReal) (hc : 0 < c) :
    HasAdjacentForwardFactor F n ψ μ ν (c • ν₀) (κ / c) := by
  have hc' : (0 : ℝ) < c := hc
  refine ⟨div_pos h.1 hc', fun j hj W W' hW hW' l a b ha hb h₀ s => ?_⟩
  obtain ⟨hi, he⟩ := h.2 j hj W W' hW hW' l a b ha hb h₀ s
  refine ⟨hi, he.trans ?_⟩
  simp only [measureReal_def, Measure.smul_apply, show c • ν₀ (O[n,l]) = (c : ENNReal) * ν₀ (O[n,l]) from rfl,
    ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul, Complex.ofReal_div]
  have hn : (c.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc'.ne'
  field_simp
  exact (mul_div_cancel_right₀ _ hn).symm

set_option maxHeartbeats 2600000 in
/-- In pivot rank at least two the forward factor is the uniform principal
orbit mass ratio. -/
theorem hasAdjacentForwardFactor_succ (hψ : (T).additiveConductor ψ = 0)
    (dn : Measure U[n + 1 + 1]) [dn.IsHaarMeasure] [dn.Regular] [dn.IsMulRightInvariant]
    (dn' : Measure U[n + 1]) [dn'.IsHaarMeasure] [dn'.Regular] [dn'.IsMulRightInvariant]
    (ν : Measure Q[n + 1 + 1]) (ν₀ : Measure Q[n + 1])
    (hν : IsCompatible U[n + 1 + 1] η[n + 1] dn ν)
    (hν₀ : IsCompatible U[n + 1] η[n] dn' ν₀)
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F μ n ν ν₀ κ) :
    HasAdjacentForwardFactor F (n + 1) ψ μ ν ν₀ κ := by
  refine ⟨hκ.1, fun j hj W W' hW hW' l a b ha hb h₀ s => ?_⟩
  have hr := equalRankNormalizedLastRowReduction F μ n ψ hψ dn dn' ν ν₀ hν hν₀ κ hκ hj
    ψ W W' hW hW' s
  let Z := inverseWhittakerCorankRestriction F ψ W'
  have he : corankOneIntegrand ψ abv W Z (s - 1 / 2) =
      (O[n + 1,l]).indicator (fun _ => a * b) := by
    funext q
    by_cases hq : q ∈ O[n + 1,l]
    · rw [Set.indicator_of_mem hq]
      obtain ⟨k, hk, rfl⟩ := hq
      have hd := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
        (equalRankPrincipalLevel_le_integral F n l hk)
      have hn : abv k.val.det = 1 := congrArg (fun z : NNRealˣ => (z.val : ℝ)) hd
      change corankOneIntegrand ψ abv W Z (s - 1 / 2) (Quotient.mk _ k) = _
      have hz : Z.val k = b := hb k hk
      rw [corankOneIntegrand_mk, ha k hk, hz, determinantWeight, hn, Complex.ofReal_one,
        Complex.one_cpow, mul_one]
    · rw [Set.indicator_of_notMem hq]
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have hz : Z.val g = 0 := h₀ g hq
      rw [corankOneIntegrand_mk, hz, mul_zero, zero_mul]
  have hm := hν₀.compactOpenQuotientOrbit_mass (J[n + 1,l]) (isCompact_standardKirillovLevel F _ l)
  have ho : MeasurableSet (O[n + 1,l]) :=
    (isOpen_compactOpenQuotientOrbit U[n + 1] (J[n + 1,l])).measurableSet
  have hi : CorankOneConverges ψ abv ν₀ W Z (s - 1 / 2) := by
    rw [CorankOneConverges, he]
    exact (integrableOn_const hm.2.ne).integrable_indicator ho
  refine ⟨hr.1.mpr hi, ?_⟩
  rw [hr.2, corankOneIntegral, he, integral_indicator ho, integral_const, measureReal_def,
    Measure.restrict_apply_univ, Complex.real_smul]
  rfl

end Langlands.Shahidi

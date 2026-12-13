import Langlands.Representation.Shahidi.AdjacentNormalization

/-! # Evaluation of the forward adjacent integral for a Kirillov test -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixBorel : BorelSpace (Matrix (Fin (m + 1)) (Fin 1) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin (m + 1) → Fin 1 → F.Carrier))

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "Q" => LeftUnipotentQuotient m F.Carrier
local notation "abv" => normalizedAbsoluteValue T
open RankinSelberg.InducedTailIntermediate
local notation "N" => upperUnipotent (m + 1) F.Carrier
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
local notation "G₊" => GeneralLinear (m + 1 + 1) F.Carrier
local notation "σ" => swapRank 1 (m + 1) F.Carrier
private local instance glTopologicalGroup : IsTopologicalGroup G :=
  (T).generalLinearTopologicalGroup (m + 1)

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (W : WhittakerFunctions ψ (1 + m))
  (W' : InverseWhittakerFunctions ψ m)
local notation "C" => whittakerRankCast ψ (Nat.add_comm 1 m) W
local notation "U" => adjacentWhittakerRestriction F m ψ C
local notation "G₀" => GeneralLinear m F.Carrier
local notation "Q₀" => LeftQuotient (upperUnipotent m F.Carrier)
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
local notation "J" => standardKirillovLevel F m
local notation "O" => standardKirillovOrbit F m
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

variable (ν : Measure (LeftQuotient (upperUnipotent m F.Carrier)))

/-- The restriction of the inverse-character Whittaker function at the
standard orbit has value the reciprocal of its mass and vanishes off it. -/
def AdjacentForwardTest (l : ℕ) : Prop :=
  (∀ k ∈ J l, W'.val (rankInclusion 1 k) = (((ν.real (O l))⁻¹ : ℝ) : ℂ)) ∧
  (∀ g : G₀, (Quotient.mk _ g : Q₀) ∉ O l → W'.val (rankInclusion 1 g) = 0)

/-- A level for the larger function can be chosen before the test vector. -/
theorem exists_adjacentForwardLevel (L : OpenSubgroup G₂)
    (hL : ∀ (g : G₂) (k : L), W.val (g * k.val) = W.val g) :
    ∃ l₀ : ℕ, 0 < l₀ ∧ ∀ l ≥ l₀, ∀ k ∈ J l, (U).val (rankInclusion 1 k) = W.val 1 := by
  obtain ⟨l₀, hl₀, h⟩ := exists_adjacentExchangeFixed F m ψ W 0 L hL ⊤ (fun _ _ => rfl)
  refine ⟨l₀, hl₀, fun l hl k hk => ?_⟩
  have he : standardKirillovInclusion F m k = rankInclusion 1 k :=
    standardKirillovInclusion_eq_mirabolicLevi F m k
  have hk' := standardKirillovInclusion_mem_principalLevel F m k hk
  rw [he] at hk'
  have hz := adjacentExchangeFixed_restriction F m ψ W 0 (h l hl) 1 ⟨_, hk'⟩
  rw [one_mul] at hz
  refine hz.trans ?_
  change (C).val (rankInclusion 1 1) = _
  rw [map_one, whittakerRankCast_apply, map_one]

variable (μ : AdditiveHaarMeasure F.Carrier)
local notation "M" => unipotentQuotientHaar F.Carrier m

set_option maxHeartbeats 2600000 in
/-- The mass cancels in the normalized forward integral at every parameter. -/
theorem adjacentForwardTest_integral (κ : ℝ) (hn : AdjacentNormalization.{uF, uV} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) {l j : ℕ}
    (hl : ∀ k ∈ J l, (U).val (rankInclusion 1 k) = W.val 1)
    (ht : AdjacentForwardTest F m ψ W' ν l) (hj : 0 < j) (hf : AdjacentExchangeFixed F m ψ W W' j)
    (s : ℂ) :
    let A := adjacentWhittakerAverage F m ψ C μ j
    CorankOneConverges ψ abv M A W' s ∧ corankOneIntegral ψ abv M A W' s = (κ : ℂ) * W.val 1 := by
  let : ν.IsOpenPosMeasure := hn.1
  let : IsFiniteMeasureOnCompacts ν := hn.2.1
  have hm := standardKirillovOrbit_mass_pos F m ν l
  have hr := adjacentWhittakerAverage_corankOne F m ψ C μ j W' s hμ M
  have h := hn.2.2.2.2 j hj U W' (adjacentExchangeFixed_restriction F m ψ W W' hf) hf.2
    l _ _ hl ht.1 ht.2 (s - 1 / 2)
  refine ⟨hr.1.mpr h.1, hr.2.trans (h.2.trans ?_)⟩
  rw [Complex.ofReal_inv, mul_left_comm (ν.real (O l) : ℂ),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne'), mul_one]

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)

/-- Conjugate Whittaker coefficients of a standard Kirillov test realize
the inverse-character test on the upper-left inclusion. -/
theorem IsAdjacentKirillovTest.forward (ℓ : glFunctionals ψ m π)
    {l : ℕ} {v t : V} (ht : IsAdjacentKirillovTest F m π ψ ℓ ν l v t)
    (hw : ∀ g, W'.val g = starRingEnd ℂ (ℓ.val (π g t))) :
    AdjacentForwardTest F m ψ W' ν l := by
  have he (k : G₀) : W'.val (rankInclusion 1 k) =
      starRingEnd ℂ (ℓ.val (π (standardKirillovInclusion F m k) t)) := by
    rw [hw, standardKirillovInclusion_eq_mirabolicLevi]
    rfl
  constructor
  · intro k hk
    rw [he, ht.2.1 k hk, Complex.conj_ofReal]
  · intro g hg
    rw [he, ht.2.2 g hg, map_zero]

end Langlands.Shahidi

import Langlands.Representation.Shahidi.AdjacentContinuation
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Quotient reflection and the adjacent column integral -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF uV uW uZ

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

local notation "M" => unipotentQuotientHaar F.Carrier m
local notation "qF" => PadicField.TopologicalData.residueCardinality T
local notation "e" => quotientReflectionHomeomorph (m + 1) F.Carrier

set_option maxHeartbeats 2300000 in
/-- The canonical JPSS measure is unchanged by quotient reflection. Its
normalization can be detected on a single principal compact open orbit. -/
theorem reflectedQuotientMeasure_unipotentQuotientHaar :
    reflectedQuotientMeasure r F.Carrier M = M := by
  let := unipotentHaar_isMulRightInvariant F.Carrier m
  have h := unipotentQuotientHaar_isCompatible F.Carrier m
  let : (M).Regular := h.regular
  let : (reflectedQuotientMeasure r F.Carrier M).Regular := reflectedQuotientMeasure_regular r F.Carrier M
  obtain ⟨c, hc, he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient N UpperUnipotent.isClosed
    (unipotentHaar F.Carrier m) (reflectedQuotientMeasure r F.Carrier M) M
    ((reflectedQuotientMeasure_ne_zero_iff r F.Carrier M).mpr h.nonzero) h.nonzero
    (reflectedQuotientMeasure_right_invariant r F.Carrier M h.right_invariant) h.right_invariant
  let L := Conductor.principalLevelOpenSubgroup F.Carrier m 1
  let S := compactOpenQuotientOrbit N L
  have hm := h.compactOpenQuotientOrbit_mass L (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier m 1)
  have hf (x : Q) (hx : x ∈ S) : e x ∈ S := by
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨_, quotientReflection_mem_principalLevel F m g (j := 1) hg, rfl⟩
  have hs : e ⁻¹' S = S := by
    ext x
    exact ⟨fun hx => (quotientReflectionHomeomorph_involutive r F.Carrier x) ▸ hf _ hx, hf x⟩
  have ha := congrArg (fun μ : Measure Q => μ S) he
  change (Measure.map e M) S = (ENNReal.ofReal c • M) S at ha
  rw [Measure.map_apply (e).continuous.measurable (isOpen_compactOpenQuotientOrbit N L).measurableSet,
    hs, Measure.smul_apply, smul_eq_mul] at ha
  have hpos : 0 < ((M) S).toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have hb := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hb
  have hc1 : c = 1 := mul_right_cancel₀ hpos.ne' (hb.symm.trans (one_mul _).symm)
  rw [he, hc1, ENNReal.ofReal_one, one_smul]

variable (μ : AdditiveHaarMeasure F.Carrier)

/-- A phased column average of the quotient integral with canonical measure. -/
def adjacentPhasedQuotient (s : ℂ) (P : OpenAddSubgroup XMat) : ℂ :=
  ∫ X in (P : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
    adjacentQuotientColumn F m ψ M W W' s X ∂rectangularMeasure μ r 1

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {V' : Type uW} [AddCommGroup V'] [Module ℂ V']
  (π : Representation ℂ (GeneralLinear (m + 1 + 1) F.Carrier) V)
  (τ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V')
  (ℓ : glFunctionals ψ (m + 1) π) (ℓ' : glInverseFunctionals ψ m τ)

set_option maxHeartbeats 4300000 in
/-- The phased quotient integral is the reflected gamma value times the
normalized forward test and the model sign. The column subgroup only needs
to contain the box for the chosen averaging level. -/
theorem adjacentPhasedQuotient_eq_gamma (Γ : RationalFunctions)
    (hΓ : UnequalRankGammaEquation (Nat.lt_succ_self m) qF ψ abv M μ π τ ℓ ℓ' Γ)
    (ν : Measure Q₀) (κ : ℝ) (hn : AdjacentNormalization.{uF, uZ} F m ψ μ ν κ)
    (hμ : IsRowSelfDual ψ μ r) :
    ∃ ζ : ℂˣ, HasModelMinusOneScalar τ ℓ' ζ ∧
    ∀ (W : WhittakerFunctions ψ (1 + m)) (W' : InverseWhittakerFunctions ψ m),
      whittakerRankCast ψ (Nat.add_comm 1 m) W ∈ (coefficientModel π ℓ).toSubmodule →
      W' ∈ (coefficientModel τ ℓ').toSubmodule →
      ∀ L : OpenSubgroup G₂, (∀ (g : G₂) (k : L), W.val (g * k.val) = W.val g) →
      ∀ l j : ℕ, (∀ k ∈ J l, (adjacentWhittakerRestriction F m ψ
        (whittakerRankCast ψ (Nat.add_comm 1 m) W)).val (rankInclusion 1 k) = W.val 1) →
      AdjacentForwardTest F m ψ W' ν l → 0 < j → AdjacentExchangeFixed F m ψ W W' j →
      (∀ s X, Integrable (rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X) M) →
      ∀ P : OpenAddSubgroup XMat, IsCompact (P : Set XMat) → adjacentColumnBox F m ψ j ≤ P →
      ∀ s : ℂ, Γ.denom.eval (spectralPoint qF (1 - s)) ≠ 0 →
      adjacentPhasedQuotient F m ψ W W' μ s P = (ζ : ℂ) ^ r *
        (Γ.eval (RingHom.id ℂ) (spectralPoint qF (1 - s)) * ((κ : ℂ) * W.val 1)) := by
  obtain ⟨ζ, hζ, h⟩ := adjacentGamma_dual_eval F m ψ M π τ ℓ ℓ' μ Γ hΓ
  refine ⟨ζ, hζ, ?_⟩
  intro Z Z' hZ hZ' L hL l j hl ht hj hf hi P hc hP s hs
  let Y := whittakerRankCast ψ (Nat.add_comm 1 m) Z
  obtain ⟨B, hB⟩ := adjacentExchange_cast_fixed F m ψ Z L hL
  let A := adjacentWhittakerAverage F m ψ Y μ j
  have hA : A ∈ (coefficientModel π ℓ).toSubmodule :=
    adjacentWhittakerAverage_mem F m ψ Y μ j B hB π ℓ hZ
  have hval (t : ℂ) := (adjacentForwardTest_integral F m ψ Z Z' ν μ κ hn hμ hl ht hj hf t).2
  let := unipotentHaar_isMulRightInvariant F.Carrier m
  have hr := (unipotentQuotientHaar_isCompatible F.Carrier m).right_invariant
  have hd (t : ℂ) := adjacentExchange_eq_dual_average F m ψ Z Z' μ M hr L hL hj hf P hc hP t (hi t)
  dsimp only at hd
  rw [reflectedQuotientMeasure_unipotentQuotientHaar] at hd
  exact (hd s).2.trans (h ⟨A, hA⟩ ⟨Z', hZ'⟩ _ hval (fun t => (hd t).1) s hs)

end Langlands.Shahidi

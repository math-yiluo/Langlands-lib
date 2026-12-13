import Langlands.Representation.Shahidi.AdjacentQuotientColumnStability
import Langlands.Representation.Shahidi.AdjacentDualAverage
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof

/-! # Stabilized adjacent exchange as a dual corank-one integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.UniformRankOneTwist

universe uF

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
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier m
private local instance glTopologicalGroup : IsTopologicalGroup G :=
  (T).generalLinearTopologicalGroup (m + 1)

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (W : WhittakerFunctions ψ (1 + m))
  (W' : InverseWhittakerFunctions ψ m)
local notation "C" => whittakerRankCast ψ (Nat.add_comm 1 m) W

/-- Simultaneous right invariance at the pivot level and its diagonal
image in the larger rank. -/
def AdjacentExchangeFixed (j : ℕ) : Prop :=
  (∀ (g : G₂) (k : K j), W.val (g * σ (rankInclusion 1 k.val)) = W.val g) ∧
  ∀ (g : G) (k : K j), W'.val (g * k.val) = W'.val g

theorem exists_adjacentExchangeFixed (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g)
    (L : OpenSubgroup G) (hL : ∀ (g : G) (k : L), W'.val (g * k.val) = W'.val g) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j ≥ j₀, AdjacentExchangeFixed F m ψ W W' j := by
  have hσ : Continuous (σ : G₊ → G₂) :=
    (GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr (Nat.add_comm r 1))).continuous
  let M := (J.comap (σ).toMonoidHom hσ).comap (rankInclusion 1)
    (GeneralLinear.rankInclusionContinuous 1).continuous ⊓ L
  obtain ⟨j₀, hj₀, h⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier m
    (M.isOpen.mem_nhds M.one_mem)
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  have hm (k : K j) : k.val ∈ M :=
    h (Conductor.principalLevelSubgroup_antitone F.Carrier m hj k.property)
  exact ⟨fun g k => hJ g ⟨_, (hm k).1⟩, fun g k => hL g ⟨_, (hm k).2⟩⟩

theorem adjacentExchangeFixed_restriction {j : ℕ} (hj : AdjacentExchangeFixed F m ψ W W' j)
    (g : G) (k : K j) :
    (adjacentWhittakerRestriction F m ψ C).val (g * k.val) =
      (adjacentWhittakerRestriction F m ψ C).val g := by
  change (C).val (rankInclusion 1 (g * k.val)) = (C).val (rankInclusion 1 g)
  rw [whittakerRankCast_apply, whittakerRankCast_apply, map_mul, map_mul]
  exact hj.1 _ k

theorem adjacentExchange_cast_fixed (J : OpenSubgroup G₂)
    (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g) :
    ∃ L : OpenSubgroup G₊, ∀ (g : G₊) (k : L), (C).val (g * k.val) = (C).val g := by
  have hσ : Continuous (σ : G₊ → G₂) :=
    (GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr (Nat.add_comm r 1))).continuous
  refine ⟨J.comap (σ).toMonoidHom hσ, fun g k => ?_⟩
  rw [whittakerRankCast_apply, whittakerRankCast_apply, map_mul]
  exact hJ (σ g) ⟨σ k.val, k.property⟩

variable [MeasurableSpace (LeftUnipotentQuotient m F.Carrier)]
  [BorelSpace (LeftUnipotentQuotient m F.Carrier)]

set_option maxHeartbeats 1300000 in
/-- A sufficiently large column truncation of the phased unfolded quotient
is a single dual integral of the averaged translate. -/
theorem adjacentExchange_eq_dual_average (μ : AdditiveHaarMeasure F.Carrier) (ν : Measure Q)
    (hν : ∀ g : G, MeasurePreserving (rightTranslate N g) ν ν)
    (J : OpenSubgroup G₂) (hJ : ∀ (g : G₂) (k : J), W.val (g * k.val) = W.val g)
    {j : ℕ} (hj : 0 < j) (hf : AdjacentExchangeFixed F m ψ W W' j)
    (P : OpenAddSubgroup XMat) (hc : IsCompact (P : Set XMat)) (hP : adjacentColumnBox F m ψ j ≤ P)
    (s : ℂ) (hi : ∀ X, Integrable (rectangularExchangeQuotientIntegrand F m 0 ψ W W' s X) ν) :
    let A := adjacentWhittakerAverage F m ψ C μ j
    let D := firstDualFunction ψ r A
    let D' := secondDualFunction ψ m W'
    let ν' := reflectedQuotientMeasure r F.Carrier ν
    CorankOneConverges (ψ.scale (-1)) abv ν' D D' s ∧
      (∫ X in (P : Set XMat), ψ.complex (-(X (Fin.last m) 0)) *
        adjacentQuotientColumn F m ψ ν W W' s X ∂rectangularMeasure μ r 1) =
        corankOneIntegral (ψ.scale (-1)) abv ν' D D' s := by
  intro A D D' ν'
  obtain ⟨L, hL⟩ := adjacentExchange_cast_fixed F m ψ W J hJ
  have he := adjacentExchange_eq_dual_corankOne F m ψ ν hν W W' s
  obtain ⟨ha, hb⟩ := adjacentWhittakerAverage_dual F m ψ C μ j L hL ν' D' s
    (fun X => (he X).1.mp (hi X))
  refine ⟨ha, ?_⟩
  rw [adjacentQuotientColumn_stable F m ψ ν W W' s hν J hJ hj hf.1 hf.2 _ P hc hP]
  refine Eq.trans ?_ hb.symm
  apply integral_congr_ae
  filter_upwards with X
  exact congrArg (ψ.complex (-(X (Fin.last m) 0)) * ·) (he X).2

end Langlands.Shahidi

import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation

/-! # Shahidi's local-coefficient relation for a given intertwining integral

The relation `ω₀(-1)^{-(n+1)} C_num L'_t(A f) = C_den Λ_t(f)` between the transported Jacquet
functionals of the two-block inductions, for every intertwining integral `A` at a parameter `t`
of a right half-plane. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis MeasureTheory Plancherel
  RankinSelberg

universe u w

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

local instance relationTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance relationValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance relationLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance relationT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance relationSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance relationMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance relationBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance relationNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, u, w} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, u, w} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1

/-- An intertwining integral at `t` produces one at every common shift of `t`. -/
theorem exists_isIntertwiningIntegral_shift {N : ℕ} {B : BlockShape N}
    {ρ : Blocks.{u, w} T₀ B} {σ : Equiv.Perm (Fin B.length)} (μ : Measure F.Carrier)
    {t t' : Fin B.length → ℂ} (c : ℂ) (ht : ∀ i, t' i = t i + c)
    {A : InducedMap T₀ B ρ t (permutedBlocks σ ρ) (permutedParameter σ t)}
    (hA : IsIntertwiningIntegral μ σ ρ t A) :
    ∃ A' : InducedMap T₀ B ρ t' (permutedBlocks σ ρ) (permutedParameter σ t'),
      IsIntertwiningIntegral μ σ ρ t' A' := by
  obtain rfl : t' = fun i => t i + c := funext ht
  exact ⟨_, hA.centerShift c⟩

set_option maxHeartbeats 2500000 in
/-- The local-coefficient equation as a relation of the transported Whittaker functionals, for
an arbitrary intertwining integral at a parameter of a right half-plane: if `C` is the
Levi-stabilized local coefficient of `π₀ ⊗ π₁`, then for `Re(t 0 - t 1)` large and every
intertwining integral `A` of the transposition at `t`,
`ω₀(-1)^{-(n+1)} C_num(q^{-(t₀-t₁)}) L'_t(A f) = C_den(q^{-(t₀-t₁)}) Λ_t(f)`. -/
theorem leviCoefficientEquation_of_isIntertwiningIntegral
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hW : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)))
    (hW' : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation
          π₀.representation 1)))
    (ℓ₀ : glFunctionals ψ m π₀.representation) (ℓ₁ : glFunctionals ψ n π₁.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0)
    (μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μJ.IsAddHaarMeasure]
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μJ'.IsAddHaarMeasure]
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (hJ : ∀ (z : ℂ) (f : twoBlockCellSubmodule F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)),
      (J z).val f.val = ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
        (twoBlockEval F m n
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)
          f.val) X ∂μJ)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (hJ' : ∀ (z : ℂ) (f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 1)),
      (J' z).val f.val = ∫ X, Shahidi.jacquetIntegrand n m ψ
        (Shahidi.pairFunctional ℓ₁.val ℓ₀.val)
        (twoBlockEval F n m
          (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 1)
          f.val) X ∂μJ')
    (C : RatFunc ℂ)
    (hC : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficientFor π₀.representation
      π₁.representation ψ (rectangularMeasure ν (n + 1) (m + 1)) μJ μJ' ℓ₀.val ℓ₁.val C) :
    ∃ R : ℝ, ∀ t : Fin 2 → ℂ, R < (t 0 - t 1).re →
      C.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) ≠ 0 ∧
      ∀ A : InducedMap T₀ B₀ π t (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ t),
        IsIntertwiningIntegral (T := T₀) (B := B₀) ν.measure τ π t A →
      ∀ f : induced T₀ B₀ π t,
        ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
            C.num.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviTargetFunctional π₀ π₁ ψ J' t (A f) =
          C.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviSourceFunctional π₀ π₁ ψ J t f := by
  obtain ⟨a, ha⟩ := hC
  refine ⟨a, fun t ht => ⟨(ha (t 0 - t 1) ht).1, fun A hAt f => ?_⟩⟩
  let z := t 0 - t 1
  let s' := balancedTwoBlockParameter z
  obtain ⟨A', hAs'⟩ := exists_isIntertwiningIntegral_shift ν.measure (t' := s')
    (-((t 0 + t 1) / 2)) (balancedTwoBlockParameter_shift t) hAt
  let f' := extendParameterEquiv π t s' f
  have hcomm := extendParameterEquiv_intertwiningIntegral (-((t 0 + t 1) / 2))
    (balancedTwoBlockParameter_shift t) hAt hAs' f
  obtain ⟨hden, -, hloc⟩ := ha z ht
  obtain ⟨hc_ne, heq⟩ := hloc _ ⟨balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
    π₀ π₁ z f', rfl⟩
  have key := balancedLeviCoefficient_relation π₀ π₁ ν hν hω ψ z (hW z) (hW' z) ℓ₀ ℓ₁ hℓ₀ hℓ₁
    μJ μJ' (J z) (hJ z) (J' (-z)) (hJ' (-z)) hAs' f' _ heq
  have hL : leviTargetFunctional π₀ π₁ ψ J' t (A f) =
      (J' (-z)).val (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m)
        (Nat.succ_pos n) z π₀.representation π₁.representation
        (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
          (A' f'))) := by
    rw [← hcomm]
    rfl
  have hΛ : leviSourceFunctional π₀ π₁ ψ J t f =
      (J z).val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z f') :=
    rfl
  rw [hL, hΛ]
  exact coefficient_clear rfl hc_ne key

end Padic

end Langlands.Endoscopy.GenericIntertwining

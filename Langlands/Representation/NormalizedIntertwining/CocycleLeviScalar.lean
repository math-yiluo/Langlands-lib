import Langlands.Representation.NormalizedIntertwining.CocycleLeviOpposite
import Langlands.Representation.NormalizedIntertwining.CocycleCompositionCoefficient

/-! # The composition of the two opposite two-block intertwiners is a scalar

From Shahidi local coefficients of the pair and of the exchanged pair: at a parameter where the
two-block induction is irreducible and the source functional is nonzero, the composition of the
two opposite intertwiners, defined with the signed lifts of the Weyl element, becomes the identity
after multiplication by the product of the two coefficient values, each multiplied by its inverse
lift factor: `(ω 0 (-1))^(-(n+1))` for the coefficient of the pair and `(ω' 0 (-1))^(-(m+1))` for
that of the exchanged pair, where `ω 0` and `ω' 0` are the central characters of the first blocks
of the pair and of the exchanged pair. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory Plancherel RankinSelberg

universe uF uV

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance leviScalarTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviScalarValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviScalarLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviScalarT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviScalarSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviScalarMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviScalarBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance leviScalarNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "B₁" => Shahidi.twoBlocks (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "π'" => Classification.twoBlockFactors (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
local notation "τ" => (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))

/-- From a relation `k · a · Λ'(M f) = b · Λ(f)` with `b ≠ 0`, the coefficient form
`(k a / b) · Λ'(M f) = Λ(f)`. -/
theorem coefficient_of_relation {k a b x y : ℂ} (hb : b ≠ 0) (h : k * a * x = b * y) :
    k * a / b * x = y := by
  rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ y hb]

set_option maxHeartbeats 2500000 in
/-- At every parameter where both intertwiners are regular, the two-block induction is
irreducible, the source functional is nonzero and the two coefficient denominators do not vanish,
the composition of the two opposite intertwiners (signed lifts) becomes the identity after
multiplication by `(ω' 0 (-1))^(-(m+1)) C₂(q^{-(s₁-s₀)}) · (ω 0 (-1))^(-(n+1)) C₁(q^{-(s₀-s₁)})`:
the product of the two Shahidi local coefficient values, each with its inverse lift factor. -/
theorem leviOppositeCompositionIsScalar
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    {ω' : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω' : ∀ i, Classification.HasScalarCharacter (π' i).representation GeneralLinear.scalar
      (ω' i))
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hW : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)))
    (hW₁ : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 1)))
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
    (hJa : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m)
        (Nat.succ_pos n) z π₀.representation π₁.representation,
      IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J y).val (f y)) z)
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
    (hJ'a : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
        (Nat.succ_pos m) z π₁.representation π₀.representation,
      IsFlatShahidiSourceFamily n m π₁.representation π₀.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J' y).val (f y)) z)
    (M₁ : RationalFamily π (permutedBlocks (T := T₀) (B := B₀) τ π) id
      (permutedParameter (B := B₀) τ))
    (hM₁ : IsUnnormalizedPresentation ν.measure τ π M₁)
    (M₂ : RationalFamily (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedBlocks (T := T₀) (B := permutedShape B₀ τ) τ
        (permutedBlocks (T := T₀) (B := B₀) τ π)) id
      (permutedParameter (B := permutedShape B₀ τ) τ))
    (hM₂ : IsUnnormalizedPresentation ν.measure τ (permutedBlocks (T := T₀) (B := B₀) τ π) M₂)
    (C₁ : RatFunc ℂ)
    (hC₁ : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficientFor π₀.representation
      π₁.representation ψ (rectangularMeasure ν (n + 1) (m + 1)) μJ μJ' ℓ₀.val ℓ₁.val C₁)
    (C₂ : RatFunc ℂ)
    (hC₂ : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficientFor π₁.representation
      π₀.representation ψ (rectangularMeasure ν (m + 1) (n + 1)) μJ' μJ ℓ₁.val ℓ₀.val C₂)
    (s : Fin 2 → ℂ) (hs₁ : M₁.IsRegularAt s)
    (hs₂ : M₂.IsRegularAt (permutedParameter (B := B₀) τ s))
    (hirr : (induced T₀ B₀ π s).IsIrreducible)
    (hΛ : leviSourceFunctional π₀ π₁ ψ J s ≠ 0)
    (hd₁ : C₁.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
      (s 0 - s 1)) ≠ 0)
    (hd₂ : C₂.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
      (s 1 - s 0)) ≠ 0) :
    OppositeCompositionIsScalar π τ (Equiv.swap_mul_self (0 : Fin 2) 1) M₁ M₂ s
      (((ω' 0 (-1) : ℂ) ^ (m + 1))⁻¹ *
          C₂.num.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s 1 - s 0)) /
          C₂.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
            (s 1 - s 0)) *
        (((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
          C₁.num.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)) /
          C₁.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
            (s 0 - s 1)))) := by
  have hex₁ := leviCoefficientEquation_halfPlane π₀ π₁ ν hν hω ψ hW (fun z => hW₁ (-z)) ℓ₀ ℓ₁
    hℓ₀ hℓ₁ μJ μJ' J hJ J' hJ' M₁ hM₁ C₁ hC₁
  have h₁ := leviCoefficientEquation_of_halfPlane π₀ π₁ ψ J hJa J' hJ'a M₁ _ C₁.num C₁.denom hex₁
    s hs₁
  have hex : ∀ P : RationalFamily π' (permutedBlocks (T := T₀) (B := B₁) τ π') id
        (permutedParameter (B := B₁) τ), IsUnnormalizedPresentation ν.measure τ π' P →
      ∀ t' : Fin 2 → ℂ, P.IsRegularAt t' → ∀ f : induced T₀ B₁ π' t',
        ((ω' 0 (-1) : ℂ) ^ (m + 1))⁻¹ * C₂.num.eval (spectralPoint
            F.canonicalTopologicalData.residueCardinality (t' 0 - t' 1)) *
            leviTargetFunctional π₁ π₀ ψ J t' (P.value t' f) =
          C₂.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
            (t' 0 - t' 1)) * leviSourceFunctional π₁ π₀ ψ J' t' f :=
    fun P hP => leviCoefficientEquation_of_halfPlane π₁ π₀ ψ J' hJ'a J hJa P _ C₂.num C₂.denom
      (leviCoefficientEquation_halfPlane π₁ π₀ ν hν hω' ψ hW₁ (fun z => hW (-z)) ℓ₁ ℓ₀
        hℓ₁ hℓ₀ μJ' μJ J' hJ' J hJ P hP C₂ hC₂)
  have h₂ := leviOppositeCoefficientEquation π₀ π₁ ψ J J' ν.measure M₂ hM₂ _ C₂.num C₂.denom
    hex s hs₂
  exact oppositeCompositionIsScalar_of_coefficients (Equiv.swap_mul_self (0 : Fin 2) 1) M₁ M₂
    hirr (leviSourceFunctional π₀ π₁ ψ J s) (leviTargetFunctional π₀ π₁ ψ J' s)
    ((leviSourceFunctional π₀ π₁ ψ J s).comp
      (inducedIdentityInv (σ := τ * τ) π s (Equiv.swap_mul_self (0 : Fin 2) 1)))
    hΛ (fun f => congrArg (leviSourceFunctional π₀ π₁ ψ J s)
      (inducedIdentityInv_inducedIdentity π s (Equiv.swap_mul_self (0 : Fin 2) 1) f))
    (fun f => coefficient_of_relation hd₁ (h₁ f))
    (fun g => coefficient_of_relation hd₂ (h₂ g))

end Padic

end Langlands.NormalizedIntertwining

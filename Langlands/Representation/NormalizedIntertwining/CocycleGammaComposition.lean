import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentDualFactors
import Langlands.Representation.NormalizedIntertwining.CocycleIdentity
import Langlands.Representation.NormalizedIntertwining.CocycleInputs
import Langlands.Representation.Shahidi.TwoBlocks

/-! # The two-block gamma composition input for the adjacent inverse -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The two opposite values for an involutive block permutation compose to the identity
after multiplication by `c`. -/
def OppositeCompositionIsScalar {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, uV} T B) (σ : Equiv.Perm (Fin B.length)) (hσ : σ * σ = 1)
    (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (P₂ : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ))
    (s : Fin B.length → ℂ) (c : ℂ) : Prop :=
  c • (P₂.value (permutedParameter σ s)).comp (P₁.value s) = inducedIdentity π s hσ

variable (F) {N : ℕ} {B : BlockShape N}

/-- The composition of two opposite unnormalized intertwiners, with the signed lifts
and self-dual field measure, multiplied by the product of the two gamma values. -/
def GammaCompositionFor
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (i j : Fin B.length) : Prop :=
  let σ := Equiv.swap i j
  ∀ (M₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (M₂ : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ)),
    IsSelfDualUnnormalizedPresentation F ψ ν σ π M₁ →
    IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) σ
      (permutedBlocks σ π) M₂ →
    ∀ (G₁ G₂ : RationalFunctions),
      letI := F.canonicalTopologicalData.topology
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π i) (contragredientBlock π j) G₁ →
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π j) (contragredientBlock π i) G₂ →
      ∃ U : Set (Fin B.length → ℂ), IsOpen U ∧ U.Nonempty ∧
        ∀ s ∈ U, M₁.IsRegularAt s → M₂.IsRegularAt (permutedParameter σ s) →
          let q := F.canonicalTopologicalData.residueCardinality
          OppositeCompositionIsScalar π σ (Equiv.swap_mul_self i j) M₁ M₂ s
            (RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s j - s i)) G₂ *
              RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s i - s j)) G₁)

/-- Gamma composition for the swap of adjacent irreducible admissible blocks. -/
def AdjacentGammaCompositionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      GammaCompositionFor.{uF, uV} F ψ ν π i j

/-- Gamma composition for the standard ordered pair of irreducible admissible blocks. -/
def TwoBlockGammaCompositionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks m n hm hn)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    GammaCompositionFor.{uF, uV} (B := Shahidi.twoBlocks m n hm hn) F ψ ν π
      (0 : Fin 2) (1 : Fin 2)

/-- The normalized adjacent inverse follows from the unnormalized gamma composition for
standard two-block induction. -/
def NormalizedAdjacentInverseReductionStatement : Prop :=
  TwoBlockGammaCompositionStatement.{uF, uV} → NormalizedAdjacentInverseStatement.{uF, uV}

end Langlands.NormalizedIntertwining

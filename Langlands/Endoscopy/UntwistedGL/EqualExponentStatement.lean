import Langlands.Endoscopy.TwistedGL.LeviNormalization
import Langlands.Endoscopy.TwistedGL.EqualInversionShiftStatement
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetStatement
import Langlands.Endoscopy.GenericIntertwining.BlockCoefficientStatement

/-! # The untwisted block identity for equal exponents -/

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker TwistedGL
  GenericIntertwining.BlockModels

universe u v

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (w : Equiv.Perm (Fin B.length)) (e : BlockEquivalences F.canonicalTopologicalData B π' π)

local notation "𝕋" => F.canonicalTopologicalData

/-- After the permutation and the block identifications, the inducing
functional on the original tensor is unchanged. -/
def LeviNormalized : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ (h : permutedShape B w = B) (hπ : HEq (permutedBlocks w π) π')
    (ω : functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor 𝕋 B π 0).representation), ω.val ≠ 0 ∧
    ∀ x : BlockTensor 𝕋 B π,
      ω.val (PiTensorProduct.map (fun i => (e i).toLinearMap)
        (blockTensorCast 𝕋 h hπ (tensorReindex π w x))) = ω.val x

/-- Existence and uniqueness of the regular value and the identity after
induction of the indicated block equivalences. -/
def BlockIdentity (s : Fin B.length → ℂ) : Prop :=
  letI := F.canonicalTopologicalData.topology
  let H := fun R : InducedMap 𝕋 B π s π' s => IsNormalizedTo.{u,v} F ψ ν w R
  (∃! R, H R) ∧ ∀ R, H R → (induceBlocks 𝕋 B π' π e s).comp R = 1

end

/-- The L-normalized identity for equal shifts on all inversions,
in particular for a common determinant twist. -/
def EqualExponentStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ}, 0 < n → ∀ (B : BlockShape n)
    (π' π : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (w : Equiv.Perm (Fin B.length)) (e : BlockEquivalences F.canonicalTopologicalData B π' π)
    (s : Fin B.length → ℂ),
    letI := F.canonicalTopologicalData.topology
    (∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation) →
    (∀ i, Classification.RankIso (π i) (π (w i))) →
    permutedParameter (B := B) w s = s →
    (∀ ij ∈ permutationInversions B.length w, s ij.1 = s ij.2) →
    LeviNormalized.{u,v} F ψ B π' π w e → BlockIdentity.{u,v} F ψ ν B π' π w e s

/-- The three analytic inputs to the equal-exponent identity. -/
def EqualExponentReductionStatement : Prop :=
  JacquetExistence.{u,max u v} → ChamberCoefficient.{u,v} → EqualInversionShiftStatement.{u,v} →
    EqualExponentStatement.{u,v}

end Langlands.Endoscopy.UntwistedGL

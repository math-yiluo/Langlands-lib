import Langlands.Representation.NormalizedIntertwining.SpehBlockStageCoordinates
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy

/-! # The normalized intertwiner from the sorted list of GL blocks -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining

universe uF uV

section Reordering

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {N : ℕ} (D : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData D)
  (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length))

local notation "𝕋" => F.canonicalTopologicalData

/-- Intertwiners from the list read in order `r` to the original list. -/
abbrev ReorderingMap :=
  InducedMap 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π) (permutedParameter r⁻¹ s) π s

set_option maxHeartbeats 800000 in
/-- Transport the target of an operator for `r` by cancellation of the two
permutations, on the shape, representations and parameters simultaneously. -/
def reorderingMap
    (R : InducedMap 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π) (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π))
      (permutedParameter (B := permutedShape D r⁻¹) r (permutedParameter r⁻¹ s))) :
    ReorderingMap F D π s r :=
  letI := F.canonicalTopologicalData.topology
  let e := inducedCast 𝕋 (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq 𝕋 D r π)
    (heq_of_eq (permutedParameter_undoSort D r s))
  let a := e.toIntertwiningMap.comp R
  a

set_option maxHeartbeats 1000000 in
/-- The operator of §3.3 from the second ordering to the first, with its
normalization imposed before the canonical target identification. -/
def IsReorderingValue
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar 𝕋 ψ) (A : ReorderingMap F D π s r) : Prop :=
  ∃ R, IsNormalizedValue.{uF, uV} F ψ ν (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π)
    (permutedParameter (B := D) r⁻¹ s) R ∧ A = reorderingMap.{uF, uV} F D π s r R

end Reordering

set_option maxHeartbeats 1000000 in
/-- Nonvanishing in AGIKMS Lemma 3.3.1 before corestriction to the image.
The second step can be any normalized operator regular at the original list. -/
def ReorderingNonzeroStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (D : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData D)
    (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    Antitone (fun i => (s (r i)).re) →
    (∃! A, IsReorderingValue F D π s r ψ ν A) ∧
    ∀ A, IsReorderingValue F D π s r ψ ν A →
      A ≠ 0 ∧ ∀ (w : Equiv.Perm (Fin D.length)) R,
        IsNormalizedValue F ψ ν w π s R → R.comp A ≠ 0

end Langlands.Endoscopy.TwistedGL

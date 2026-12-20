import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSlice

/-! # Jacquet compatibility for adjacent GL blocks -/

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels

universe u v

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

/-- Compatibility of full and pair Jacquet evaluations on arbitrary
sections in the two orders of adjacent tempered blocks. -/
def JacquetSliceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (π : Blocks.{u,max u v} F.canonicalTopologicalData B),
    (∀ a, (π a).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π a).representation) →
    ∀ (i j : Fin B.length) (hij : i.val + 1 = j.val), HasJacquetSlices.{u,v} ν π hij

/-- Application of the slice comparison to every permutation. -/
theorem JacquetSliceStatement.chamberCoefficient (hs : JacquetSliceStatement.{u,v})
    (hj : JacquetExistence.{u,max u v}) (h : TwoBlockCoefficientStatement.{u,v}) :
    ChamberCoefficient.{u,v} := by
  apply chamberCoefficient_of_adjacent.{u,v} hj
  intro p hp F ψ ν N B π hπ i j hij
  exact HasJacquetSlices.hasCoefficient.{u,v} (π := π) (ν := ν) hij hj h hπ
    (hs F ψ ν B π hπ i j hij)

end Langlands.Endoscopy.GenericIntertwining.BlockLine

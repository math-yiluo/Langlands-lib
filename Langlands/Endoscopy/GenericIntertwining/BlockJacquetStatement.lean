import Langlands.Endoscopy.GenericIntertwining.BlockJacquet

/-! # Holomorphic Jacquet families for tempered GL blocks -/

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining MeasureTheory HarmonicAnalysis Whittaker

universe u v

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

/-- A nonzero generic functional on the tempered inducing tensor determines
an entire family of Whittaker functionals on standard block induction. -/
def JacquetExistence : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {N : ℕ} (B : BlockShape N)
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
    (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)),
    (∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation) →
    ω ≠ 0 → ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation →
    ∃ Ω, JacquetFamily F B π ψ μ ω Ω

end Langlands.Endoscopy.GenericIntertwining.BlockModels

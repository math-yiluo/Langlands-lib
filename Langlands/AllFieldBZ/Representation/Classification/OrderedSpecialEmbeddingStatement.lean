import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! # Embedding in an ordered product of special representations -/

namespace Langlands.AllFieldBZ.Classification

open Langlands.Classification (HasScalarCharacter IsIrreducibleSubrepresentation)
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)
open LocalFieldPackage.TopologicalData

universe uF uV

/-- Every positive-rank irreducible smooth representation embeds in a product
of special representations in weakly increasing order of real exponent. -/
def OrderedSpecialEmbeddingStatement (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) : Prop :=
  letI := T.topology
  ∀ (n : ℕ), 0 < n →
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier), π.IsIrreducible →
      ∃ (d : SegmentProductDatum.{max uF uV,uF} T n) (ω : Fin d.length → F.Carrierˣ →* ℂˣ),
        (∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) ∧
        (∀ i, HasScalarCharacter (d.blocks i).representation GeneralLinear.scalar (ω i)) ∧
        Antitone (fun i => Real.log ‖(ω i (uniformizerUnit T) : ℂ)‖ / (d.segments i).degree) ∧
        IsIrreducibleSubrepresentation d.induced.representation π.representation

end Langlands.AllFieldBZ.Classification

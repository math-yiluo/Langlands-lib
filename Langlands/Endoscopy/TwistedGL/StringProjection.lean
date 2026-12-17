import Langlands.Endoscopy.TwistedGL.UnitaryStringRows

/-! # The two standard module maps for the centered strings -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe uF uV

set_option maxHeartbeats 1800000 in
/-- For every regular choice of row reversals, the induction of `π` is realized
as the image in the reversed induction and as the quotient from the order `r`. -/
def RealizesStandardModule {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
    (v : ∀ g, Fin (S g).length → ℝ) (r : Equiv.Perm (Fin (B.flatten S).length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) : Prop :=
  ∀ Q, RegularRows F B S δ (rowReversals B S) v ψ ν Q →
  letI := F.canonicalTopologicalData.topology
  let q := rowQuotient.{uF, uV} F B S δ (rowReversals B S) v Q 0
  let j := rowEmbedding.{uF, uV} F B S δ (rowReversals B S) v Q 0
  let a := Representation.IntertwiningMap.comp j q
  let L := rowImages.{uF, uV} F B S δ v Q
  Function.Surjective q ∧ Function.Injective j ∧
  IsNormalizedValue F ψ ν (blockDiagonalPermutation B S (rowReversals B S))
    (firstBlocks F B S δ) (firstParameter B S v) a ∧
  UnitaryRowQuotients F B S δ v L ∧
  (∀ i, Nonempty (L i ≅ π i)) ∧
  Nonempty (induced F.canonicalTopologicalData B L 0 ≅
    (F.canonicalTopologicalData.normalizedProductInductionFunctor B).obj π) ∧
  ∀ R, IsReorderingValue.{uF, uV} F (B.flatten S) (firstBlocks F B S δ)
    (firstParameter B S v) r ψ ν R →
    IsStandardProjection (langlandsProjection.{uF, uV} F B S δ v Q r R)

set_option maxHeartbeats 2200000 in
/-- The standard projection of Lemma 3.3.1 for the ordered GL strings,
starting with the discrete series on the summands. -/
def StringProjectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ}, 0 < N → ∀ {B : BlockShape N} (A : Strings B) (τ : A.Series.{uF, uV} F),
    A.DiscreteSeries F τ →
    letI := F.canonicalTopologicalData.topology
    let δ := A.weightBlocks F τ
    let s := firstParameter B A.rows A.rowWeights
    let ρ := firstBlocks F B A.rows δ
    let σ := rowReversals B A.rows
    (∀ i, StrictAnti (A.rowWeights i)) ∧
    (∀ k, s k = (A.exponent k : ℂ) / 2) ∧
    Antitone (fun k => (s (A.secondOrder k)).re) ∧
    TemperedRows F B A.rows δ ∧
    (∃ J, A.IsSpehFamily F τ J) ∧
    (∃ Q, RegularRows F B A.rows δ σ A.rowWeights ψ ν Q) ∧
    (∃! R, IsReorderingValue.{uF, uV} F A.first ρ s A.secondOrder ψ ν R) ∧
    ∀ J, A.IsSpehFamily F τ J →
      RealizesStandardModule.{uF, uV} F ψ ν B A.rows δ A.rowWeights A.secondOrder
        (A.rowProducts F J)

end Langlands.Endoscopy.TwistedGL

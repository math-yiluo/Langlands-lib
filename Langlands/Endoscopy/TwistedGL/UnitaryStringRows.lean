import Langlands.Endoscopy.TwistedGL.WeightGrouping

/-! # The unitary quotients of the individual GL rows -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe uF uV

namespace Strings

variable {N : ℕ} {B : BlockShape N} (A : Strings B)
  {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- The GL input on the summands before decomposing the strings. -/
def DiscreteSeries (τ : A.Series.{uF, uV} F) : Prop :=
  ∀ i j, (A.spehDatum F τ i j).IsDiscreteSeries

/-- A representation of rank `degree i j * dimension i j` for every summand. -/
abbrev Factors :=
  ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (A.stringShape i)

/-- Each summand contributes the Speh quotient of its centered string. -/
def IsSpehFamily (τ : A.Series.{uF, uV} F) (J : A.Factors.{uF, uV} F) : Prop :=
  ∀ i j, (A.spehDatum F τ i j).IsSpeh (J i j)

/-- The normalized product in each original Levi block, with no additional twists. -/
def rowProducts (J : A.Factors.{uF, uV} F) :
    Blocks.{uF, max uF uV} F.canonicalTopologicalData B :=
  letI := F.canonicalTopologicalData.topology
  fun i => (F.canonicalTopologicalData.normalizedProductInductionFunctor
    (A.stringShape i)).obj (J i)

end Strings

set_option maxHeartbeats 1500000 in
/-- Discrete series give tempered weight blocks. The products of Speh factors
are unitarizable irreducible quotients of the resulting real twisted rows. -/
def UnitaryStringRowsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (_ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (A : Strings B) (τ : A.Series.{uF, uV} F),
    A.DiscreteSeries F τ →
    TemperedRows F B A.rows (A.weightBlocks F τ) ∧
    (∃ J, A.IsSpehFamily F τ J) ∧
    ∀ J, A.IsSpehFamily F τ J →
      UnitaryRowQuotients F B A.rows (A.weightBlocks F τ) A.rowWeights (A.rowProducts F J)

end Langlands.Endoscopy.TwistedGL

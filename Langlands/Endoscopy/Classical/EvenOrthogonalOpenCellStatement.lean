import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell
import Langlands.HarmonicAnalysis.Basic

/-! # Open-cell hypotheses for p-adic quasi-split `SO_{2m+2}`

The hypotheses on the geometry of the open Bruhat cell that
`GenericIntertwining.OpenCellComparisonStatement` places on a parabolic subgroup `D`, a
Jacquet cell `c` and a continuation subgroup `K`, stated for the data `standardParabolic`,
`jacquetCell` and `integralModel` of the matrix model of quasi-split `SO_{2m+2}` over a p-adic
field.
-/

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- The standard parabolic subgroup and the integration domain of its Jacquet cell are
closed. -/
def ClosedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d),
    IsClosed ((standardParabolic F s).P : Set (points m d)) ∧
      IsClosed ((jacquetCell F s).domain : Set (points m d))

/-- The open Bruhat cell: `(p, u) ↦ p * long⁻¹ * u` is an open embedding of `P × N_w` into
the group. -/
def OpenCellStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d),
    Topology.IsOpenEmbedding
      (fun q : (standardParabolic F s).P × (jacquetCell F s).domain =>
        (q.1 : points m d) * (jacquetCell F s).long⁻¹ * (q.2 : points m d))

/-- The lattice stabilizer `integralModel F s` is a compact open subgroup containing the long
representative of `s`. -/
def IntegralModelStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d),
    IsCompact (integralModel F s : Set (points m d)) ∧
      IsOpen (integralModel F s : Set (points m d)) ∧
      (jacquetCell F s).long ∈ integralModel F s

/-- For a continuous nontrivial additive character `ψ`, the Whittaker character restricted to the
integration domain has open kernel. -/
def WhittakerKernelStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d) (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier),
    IsOpen (((whittaker m d ψ.complex).comp (Subgroup.inclusion (jacquetCell F s).le)).ker :
      Set (jacquetCell F s).domain)

/-- The Levi projection `P → M` of a standard parabolic subgroup is continuous. -/
def ProjectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (s : StandardFlag m d),
    Continuous (standardParabolic F s).split.projection

/-- The five open-cell hypotheses together. -/
def OpenCellHypothesesStatement : Prop :=
  ClosedStatement.{u} ∧ OpenCellStatement.{u} ∧ IntegralModelStatement.{u} ∧
    WhittakerKernelStatement.{u} ∧ ProjectionStatement.{u}

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel

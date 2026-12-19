import Langlands.Endoscopy.Classical.SplitBCJacquetCell
import Langlands.HarmonicAnalysis.Basic

/-! # Open-cell hypotheses for p-adic `Sp_{2n}` and `SO_{2n+1}`

The hypotheses on the geometry of the open Bruhat cell that
`GenericIntertwining.OpenCellComparisonStatement` places on a parabolic subgroup `D`, a
Jacquet cell `c` and a continuation subgroup `K`, stated for the data `standardParabolic`,
`jacquetCell` and `integralModel` of split `Sp_{2n}` and `SO_{2n+1}` over a p-adic field.
-/

namespace Langlands.Endoscopy.SplitBC

open GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

/-- The standard parabolic subgroup and the integration domain of its Jacquet cell are
closed. -/
def ClosedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n),
    IsClosed ((standardParabolic (b := b) F c).P : Set (points b n F.Carrier)) ∧
      IsClosed ((jacquetCell (b := b) F c).domain : Set (points b n F.Carrier))

/-- The open Bruhat cell: `(p, u) ↦ p * long⁻¹ * u` is an open embedding of
`P × N` into the group. -/
def OpenCellStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n),
    Topology.IsOpenEmbedding
      (fun q : (standardParabolic (b := b) F c).P × (jacquetCell (b := b) F c).domain =>
        (q.1 : points b n F.Carrier) * (jacquetCell (b := b) F c).long⁻¹ *
          (q.2 : points b n F.Carrier))

/-- The lattice stabilizer `integralModel` is a compact open subgroup containing the long
representative of every standard parabolic subgroup. -/
def IntegralModelStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ),
    IsCompact (integralModel F b n : Set (points b n F.Carrier)) ∧
      IsOpen (integralModel F b n : Set (points b n F.Carrier)) ∧
      ∀ c : EvenOrthogonal.Cuts n, (jacquetCell (b := b) F c).long ∈ integralModel F b n

/-- For a continuous nontrivial additive character `ψ`, the pinned Whittaker character
restricted to the integration domain has open kernel. -/
def WhittakerKernelStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier),
    IsOpen (((whittaker b n ψ.complex).comp
      (Subgroup.inclusion (jacquetCell (b := b) F c).le)).ker :
        Set (jacquetCell (b := b) F c).domain)

/-- The Levi projection `P → M` of a standard parabolic subgroup is continuous. -/
def ProjectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n),
    Continuous (standardParabolic (b := b) F c).split.projection

/-- The five open-cell hypotheses together. -/
def OpenCellHypothesesStatement : Prop :=
  ClosedStatement.{u} ∧ OpenCellStatement.{u} ∧ IntegralModelStatement.{u} ∧
    WhittakerKernelStatement.{u} ∧ ProjectionStatement.{u}

end Langlands.Endoscopy.SplitBC

import Langlands.Endoscopy.Nonstandard.UnitTransferReductionByDiagram
import Langlands.Endoscopy.Nonstandard.FullLeviTransferAllMeasures

/-! # The Laurent realization for all centralizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

attribute [local instance] pointTopology pointMeasurable

/-- Ngô's Theorem 1.12.7 gives the Laurent identity at the full Levi pair
whenever the residue characteristic is good for the isogeny and both based
root data. -/
def NgoFullLeviStatement : Prop :=
  Langlands.Ngo.NonstandardStatement.{0,0,0,0,0,0} →
  ∀ {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ), M.first = Set.univ → M.second = Set.univ →
    ∀ (k : Type) [Field k] [Finite k], Langlands.Ngo.Nonstandard.GoodResidueCharacteristic ψ k →
      PrescribedDiagrams.AllMeasures.LaurentPairedInput M k

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

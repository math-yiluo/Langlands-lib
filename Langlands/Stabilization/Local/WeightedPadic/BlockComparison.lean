import Langlands.Stabilization.Local.WeightedPadic.BlockRegularity

/-! # Reduction of block regularity to existence at individual levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- Existence at individual levels, with the same standard fractions and pole-free
weight as in `BlockRegularityStatement`. -/
def BlockExistenceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ →
    ∀ N : OpenSubgroup (rationalPoints X.G), N.toSubgroup ≤ C.baseChart.L.chart.K →
      ∃ D S, C.IsWeightBlock τ N D S

/-- No choice of coherent coordinates, continuation or quotient measures
between different levels is needed for regularity and comparison. -/
def BlockComparisonStatement : Prop :=
  BlockExistenceStatement.{u,v,r} → BlockRegularityStatement.{u,v,r}

#check BlockExistenceStatement
#check BlockComparisonStatement

end Langlands.Stabilization.Local.WeightedPadic

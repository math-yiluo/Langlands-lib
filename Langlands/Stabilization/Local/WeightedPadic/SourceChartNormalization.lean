import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi

/-! # Normalizing a parabolic chart in a tower -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Keep the parabolic, embeddings and radical of `P`, using a prescribed
compact subgroup for the Iwasawa formula with the source measures. -/
def CanNormalizeChart {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X N : SourceSpace F) (P : LeviCoordinates X.α N.α) : Prop :=
  ∀ K : Subgroup (rationalPoints X.G), IsCompact (K : Set (rationalPoints X.G)) →
    (∀ g, ∃ (n : rationalPoints N.G) (u : P.chart.U) (k : K),
      g = P.chart.i n * u.val * k.val) →
    ∃ (R : SourceLevi X N) (e : R.L.P ≅ P.P), e.hom ≫ P.incl = R.L.incl ∧
      R.L.levi ≫ R.L.incl = P.levi ≫ P.incl ∧ R.L.chart.j = P.chart.j ∧
      R.L.chart.U = P.chart.U ∧ R.L.chart.K = K

/-- Normalize at a new parabolic with the same embeddings, or at one with
embeddings given by the composite of two source Levi inclusions. -/
def SourceChartNormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M),
    (∀ P : LeviCoordinates X.α M.α, P.levi ≫ P.incl = L.L.levi ≫ L.L.incl →
      P.chart.j = L.L.chart.j → CanNormalizeChart X M P) ∧
    ∀ {N : SourceSpace F} (Q : SourceLevi M N) (P : LeviCoordinates X.α N.α),
      L.L.Nested Q.L P → CanNormalizeChart X N P

#check SourceChartNormalizationStatement

end Langlands.Stabilization.Local.WeightedPadic

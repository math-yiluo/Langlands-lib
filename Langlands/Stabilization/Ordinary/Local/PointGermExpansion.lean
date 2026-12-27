import Langlands.Stabilization.Ordinary.Local.CompactLowerGerms
import Langlands.Stabilization.Ordinary.Local.GermHeightControl
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation

/-! # Ordinary weighted germ expansion from point integrals and compact lower identities -/

open Filter Topology Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.Twisted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

universe w
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M Y Z : SourceSpace F}
  {L : SourceLevi X M}

/-- Perturbed point expansions and a compatible map on stable parameters. -/
def PointGermChart (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X) : Prop :=
  PointExpansion.{w} I ∧ ∃ b : D.param.T → U.param.T, ContinuousAt b D.c ∧ b D.c = U.c ∧
    ∀ y, b (D.param.P.value y) = U.param.P.value (L.L.chart.j y)

/-- Two charts of a proper Levi in the recursion. The geometric change of
coordinates intertwines the upper rows and carries the lower germ inputs. -/
def MatchesGermChart {K : SourceLevi X Y} {J : SourceLevi X Z}
    (N : Filter (Dist M.tests)) (A : InvariantInputs K)
    (u : Dist M.tests →ₗ[ℂ] sourceGeom Y) (B : InvariantInputs J)
    (v : Dist M.tests →ₗ[ℂ] Dist Z.tests) : Prop :=
  Set.range K.L.chart.j = Set.range J.L.chart.j ∧
  ∃ r : sourceGeom Y ≃ₗ[ℂ] sourceGeom Z, A.row = B.row.comp r.toLinearMap ∧
    ∀ᶠ x in N, (r (u x)).val = v x

/-- The lower rows and germ representatives used in the recursion on a
proper Levi, with the source itself indexed by `none`. -/
def OrdinaryGermCharts {t : LocalTriplet X} {P : ComparisonDomain} {Q : GermPairDomain}
    {D : GermCentre M} {H : Type} [Fintype H] (I : InvariantInputs L) (U : GermCentre X)
    (m : H → GermPairTerm P Q t L D) (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y) : Prop :=
  let N := D.near (equisingularSupport L)
  PointGermChart.{w} I D U ∧
  (∃ a, GermHeightNeighbourhood D a) ∧
  (∀ l, CompactHeightAction (I.levis l).lower (I.lower l)) ∧
  CompactLowerExpansions I D A u ∧
  (∀ k, ∃ T : GermCentre (I.levis k).Y, PointGermChart.{w} (A k) T U ∧
    ∀ᶠ x in N, (u k x).val ∈ T.distributions) ∧
  ∃ e : Option H ≃ I.Λ,
    MatchesGermChart N (A (e none)) (u (e none)) I D.ordinary ∧
    ∀ i, MatchesGermChart N (A (e (some i))) (u (e (some i)))
      (m i).rows.invariant (m i).g

end

/-- The ordinary side of (3.3) with the same top germ for the raw row.
The top germ is unique on the equisingular filter. -/
def PointGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (P : ComparisonDomain) (Q : GermPairDomain) (H : Type) [Fintype H]
    (m : H → GermPairTerm P Q t L D) (I : InvariantInputs L)
    (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y),
    OrdinaryGermCharts.{w} I U m A u →
    let g := weightedProjection M.tests X.tests U.index {U.c} I.integral (invariantProperTerms I A u)
    RawOrbitalExpansion I D A u U g ∧
    D.Expansion U (equisingularSupport L) I.integral (invariantMiddle m) g ∧
    ∀ h, D.Expansion U (equisingularSupport L) I.integral (invariantMiddle m) h →
      h =ᶠ[D.near (equisingularSupport L)] g

end Langlands.Stabilization.Ordinary.Local

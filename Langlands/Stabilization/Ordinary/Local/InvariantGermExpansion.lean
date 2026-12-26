import Langlands.Stabilization.Ordinary.Local.InvariantGermRecursion

/-! # Constructing the invariant top germ by support of the raw weighted rows -/

open Filter Topology Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A parameter map compatible with the Levi chart transports support for
raw weighted orbital distributions in the fixed Haar coordinates. -/
def WeightedParameterSupport {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
    (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X) : Prop :=
  ∃ b : D.param.T → U.param.T, ContinuousAt b D.c ∧ b D.c = U.c ∧
    (∀ y, b (D.param.P.value y) = U.param.P.value (L.L.chart.j y)) ∧
    ∀ V : Set D.param.T, IsClopen V → D.c ∈ V →
    ∀ x : sourceGeom M, x.val ∈ (sourceTests M.d D.param.P).supported V →
      ∀ f : X.tests.Test, (∀ z, U.param.P.value z ∈ b '' V →
        (sourceTests X.d U.param.P).fn f z = 0) → I.J x f = 0

/-- Raw support and the lower expansions on the almost compact corrections
suffice to construct a common top term, unique as a germ. -/
def InvariantGermExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X)
    (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y),
    WeightedParameterSupport I D U → LowerGermRecursion I D A u →
    (∀ k, ∃ T : GermCentre (I.levis k).Y, WeightedParameterSupport (A k) T U ∧
      ∀ᶠ x in D.near (equisingularSupport L), (u k x).val ∈ T.distributions) →
    let N := D.near (equisingularSupport L)
    let R := invariantProperTerms I A u
    let g := weightedProjection M.tests X.tests U.index {U.c} I.integral R
    RawOrbitalExpansion I D A u U g ∧
    WeightedExpansion M.tests X.tests N U.index {U.c} I.integral R g ∧
    (∀ h, RawOrbitalExpansion I D A u U h → h =ᶠ[N] g) ∧
    (∀ h, WeightedExpansion M.tests X.tests N U.index {U.c} I.integral R h → h =ᶠ[N] g) ∧
    ∀ P : Dist M.tests →ₗ[ℂ] Dist X.tests,
      R =ᶠ[N] (I.integral.comp D.ordinary + P : Dist M.tests →ₗ[ℂ] Dist X.tests) →
      D.Expansion U (equisingularSupport L) I.integral P g

end Langlands.Stabilization.Ordinary.Local

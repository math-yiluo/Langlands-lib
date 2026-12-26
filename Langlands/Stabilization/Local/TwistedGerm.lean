import Langlands.Stabilization.Local.TwistedSupport
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Local interpolation of the defect from weighted germ expansions -/

noncomputable section
open Filter
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- The two expansions at compatible stable centres, with precisely the
intermediate summands to which local induction applies. -/
structure GermRows (P : ComparisonDomain) (Q : GermPairDomain) (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) where
  contains : U.Contains L D
  H : Type
  [finite : Fintype H]
  term : H → GermPairTerm P Q t L D
  g : Dist M.tests →ₗ[ℂ] Dist X.tests
  gE : Dist M.tests →ₗ[ℂ] Dist X.tests
  ordinary : D.Expansion U (equisingularSupport L) C.invariant.integral
    (∑ i, (term i).rows.invariant.integral.comp (term i).g) g
  endoscopic : D.Expansion U (equisingularSupport L) (C.E.integral C.stable)
    (∑ i, ((term i).rows.E.integral (term i).rows.stable).comp (term i).gE) gE
  comparison : U.c ∉ exceptional t U.param.P.value → EndoscopicGermIdentity L D U gE g

attribute [instance] GermRows.finite

def TwistedGermStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (P : ComparisonDomain) (Q : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (D : GermCentre M) (U : GermCentre X) (S : GermRows P Q C D U),
    let Δ := C.E.integral C.stable - C.invariant.integral
    let N := D.near (equisingularSupport L)
    (∀ᶠ d in N,
      (∑ i, (S.term i).rows.E.integral (S.term i).rows.stable ((S.term i).gE d)) =
        ∑ i, (S.term i).rows.invariant.integral ((S.term i).g d)) ∧
    (∀ f : X.tests.Q, ∀ᶠ d in N, Δ d f = Δ (D.ordinary d) f + (S.gE - S.g) d f) ∧
    ∃ φ : X.tests.Q →ₗ[ℂ] M.tests.Q,
      (∀ f, ∀ τ ∈ D.distributions, τ (φ f) = Δ τ f) ∧
      ∀ f ∈ tests t U.param.P.value, ∀ᶠ d in N,
        Δ d f = Δ (D.ordinary d) f ∧ Δ d f = d (φ f)

end Langlands.Stabilization.Local.Twisted

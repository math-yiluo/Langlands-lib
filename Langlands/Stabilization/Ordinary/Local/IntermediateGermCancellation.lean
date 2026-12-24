import Langlands.Stabilization.Ordinary.Local.RegularEquisingular

/-! # Cancellation of the strictly intermediate terms of (3.3) -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  {t : LocalTriplet X} {P : ComparisonDomain} {Q : GermPairDomain} {D : GermCentre M}
  {H : Type} [Fintype H]

def endoscopicMiddle (m : H → GermPairTerm P Q t L D) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  ∑ i, ((m i).rows.E.integral (m i).rows.stable).comp (m i).gE

def invariantMiddle (m : H → GermPairTerm P Q t L D) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  ∑ i, (m i).rows.invariant.integral.comp (m i).g

/-- The two developments at the same source and ambient centres, before comparison. -/
def PairedGermExpansion (C : ComparisonInputs t L) (U : GermCentre X)
    (m : H → GermPairTerm P Q t L D) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  D.Expansion U (equisingularSupport L) (C.E.integral C.stable) (endoscopicMiddle m) gE ∧
  D.Expansion U (equisingularSupport L) C.invariant.integral (invariantMiddle m) g

def weightedDefect (C : ComparisonInputs t L) : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  C.E.integral C.stable - C.invariant.integral

end

/-- Compare the middle terms as distributions on one neighbourhood. On each fixed
ambient test only the diagonal and the ambient defect remain, also on regular rows. -/
def IntermediateGermCancellationStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M)
    (P : ComparisonDomain) (Q : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D),
      let N := D.near (equisingularSupport L)
      let R := regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular
      endoscopicMiddle m =ᶠ[N] invariantMiddle m ∧
      ∀ (C : ComparisonInputs t L) (U : GermCentre X) gE g,
        PairedGermExpansion C U m gE g → ∀ f : X.tests.Q,
          let E := weightedDefect C
          let eqn := fun γ => E γ f = (gE - g) γ f + E (D.ordinary γ) f
          (∀ᶠ γ in N, eqn γ) ∧ ∀ᶠ i in R, eqn (M.tests.eval i)

end Langlands.Stabilization.Ordinary.Local

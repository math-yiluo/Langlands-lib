import Langlands.Stabilization.Ordinary.Local.EllipticFibreAnnihilator
import Langlands.Stabilization.Ordinary.Local.CuspidalCentralComparison
import Langlands.Stabilization.Ordinary.Local.InducedDefectDescent
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinates

/-! # Comparison of top germs modulo induction on the ambient fibre -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Weighted.Expansions Langlands.Stabilization.Local.Twisted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Descent data for one proper Levi of the source Levi. -/
def HasInducedComparisonRows {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (P : ComparisonDomain) (A : SourceLevi M R) : Prop :=
  ∃ (K : SourceLevi X R) (E : LeviTransfers K) (V : Type) (_ : NormedAddCommGroup V)
    (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (Λ : Type) (_ : Fintype Λ),
    Nonempty (InducedRows C P A K E V Λ)

/-- At a given input, the top terms agree modulo the induced subspace and agree
coordinatewise off any set of basis vectors spanning that subspace. -/
def Germs.EllipticUnipotentGermComparison {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (U : GermCentre X) (W : Submodule ℂ (Dist X.tests))
    (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests) (δ : Dist M.tests) : Prop :=
  (gE - g) δ ∈ W ∧
    ∀ (J : Type) (b : Module.Basis J ℂ U.distributions) (s : Set J),
      (∀ x : U.distributions, x.val ∈ W → x ∈ Submodule.span ℂ (b '' s)) →
      ∀ j ∉ s, rowGermCoord b (gE δ) j = rowGermCoord b (g δ) j

/-- From regular elliptic comparison on cuspidal tests and the descent and expansion
inputs, obtain the comparison on the elliptic quotient of the top fibre. -/
def EllipticUnipotentGermComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : ComparisonDomain) (Q : GermPairDomain)
    (laws : RowLaws.{0}) {I : Type} {Y : I → SourceSpace F} (A : ∀ i, SourceLevi M (Y i))
    {K : Type} [Finite K] {Z : K → SourceSpace F} (B : ∀ k, SourceLevi X (Z k)),
    L.L.IsProper → M.D.Coherent → X.D.Coherent → M.LeviCover Y A → X.LeviCover Z B →
    (∀ i, HasInducedComparisonRows C P (A i)) →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    LocalInductionHypotheses (GermPairAssertion Q) t L →
    (∀ f ∈ X.elliptic, ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
      weightedDefect C (M.tests.eval p) f = 0) →
    EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
    D.distributions ≤ Submodule.span ℂ (cuspidalComparisonGenerators P C laws.toDescentLaws) →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D) gE g,
    PairedGermExpansion C U m gE g →
    let W := parabolicFibre U B laws.toDescentLaws
    let agrees := Germs.EllipticUnipotentGermComparison U W gE g
    (∀ᶠ δ in D.near (equisingularSupport L), agrees δ) ∧
    ∀ᶠ p in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular, agrees (M.tests.eval p)

end Langlands.Stabilization.Ordinary.Local

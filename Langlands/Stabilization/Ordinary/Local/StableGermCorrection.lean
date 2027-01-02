import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.StableCentreRows

/-! # Corrections to stable regular rows in a finite sum of weighted terms -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The regular correction includes the top and intermediate contributions.
On a test in the stable kernel the two local induction hypotheses allow
one to keep just the top contribution. -/
def StableGermCorrectionTerm {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (R : StableSource M)
    (p : Module.Dual ℂ (Dist M.tests) × (Regular M.α → ℂ)) : Prop :=
  (∃ q : M.tests.Q, p = (Module.Dual.eval ℂ _ q, 0)) ∨
    ∃ (t : LocalTriplet X) (S : StableInputs t L) (Z : LocalSystemB X) (U : GermCentre X)
      (P : StabilityDomain) (Q : StableGermDomain) (J : Type) (_ : Fintype J)
      (m : J → StableGermTerm P Q S D) (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
      (f : X.tests.Q),
      let I := S.integral Z
      let A := ∑ j, ((m j).rows.integral Z).comp (m j).g
      let r := stableRow M.tests (sourceRows M R)
      S.levi = R ∧ D.Expansion U (stableEquisingularSupport L S.levi) I A g ∧
      p.1 = I.flip f ∧ (p.2 = (fun i => g (r i) f + A (r i) f) ∨
        LocalInductionHypotheses (StabilityAssertion P) t L ∧
        LocalInductionHypotheses (StableGermAssertion Q) t L ∧
        f ∈ stableKernel X.tests (sourceRows X S.ambient) ∧ p.2 = (fun i => g (r i) f))

/-- Finite linear combinations of stable weighted rows and their corrections. -/
def stableGermCorrections {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (R : StableSource M) :=
  Submodule.span ℂ {p | StableGermCorrectionTerm L D R p}

/-- The corrected regular germ represents the stable singular functional.
Its correction as a germ depends only on the functional on geometric stable inputs. -/
def StableGermCorrectionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (L : SourceLevi X M) (D : GermCentre M) (R : StableSource M),
    let B := stableSourceOver M R (D.param.fibre D.c)
    let N := regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular
    let r := stableRow M.tests (sourceRows M R)
    (∀ i ∈ L.L.regular, r i ∈ stableSourceGeom M R) ∧
    ∀ p ∈ stableGermCorrections L D R,
      (∀ᶠ i in N, p.1 (r i) - p.2 i = p.1 (D.ordinary (r i))) ∧
      (∀ q : M.tests.Q, (∀ᶠ i in N, r i q = p.1 (r i) - p.2 i) ↔
        ∀ δ ∈ B, δ q = p.1 δ) ∧
      ∀ p' ∈ stableGermCorrections L D R, (∀ δ ∈ stableSourceGeom M R, p.1 δ = p'.1 δ) →
        p.2 =ᶠ[N] p'.2

end Langlands.Stabilization.Ordinary.Local

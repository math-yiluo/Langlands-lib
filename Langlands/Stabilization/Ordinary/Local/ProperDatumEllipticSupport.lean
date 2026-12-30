import Langlands.Stabilization.Ordinary.Local.ProperDatumGermExpansion
import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentGermComparison
import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentStableGermSupport

/-! # The proper datum top germ has only induced coordinates -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Weighted.Expansions Langlands.Stabilization.Local.Twisted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- On the individual stable target, the top germ is zero modulo induction
on nearby arguments, on regular rows and on entire nearby stable fibres. -/
def ProperDatumEllipticSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) (P : ComparisonDomain)
    (laws : RowLaws.{0}) {I : Type} {Y : I → SourceSpace F} (A : ∀ i, SourceLevi M (Y i))
    {J : Type} [Finite J] {Z : J → SourceSpace F} (R : ∀ j, SourceLevi X (Z j)),
    t.Inner → L.L.IsProper → M.D.Coherent → X.D.Coherent →
    M.LeviCover Y A → X.LeviCover Z R → (∀ i, HasInducedComparisonRows C P (A i)) →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    (∀ f ∈ X.elliptic, ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
      weightedDefect C (M.tests.eval p) f = 0) →
    EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral} →
    D.distributions ≤ Submodule.span ℂ (cuspidalComparisonGenerators P C laws.toDescentLaws) →
    ∀ (B : C.E.Fibres) (d : ∀ i, (B i).T → D.param.T),
    (∀ i, FibreGermMap D (C.E.levi i) (B i) (d i)) → RationalGermCuts L D →
    ∀ i, (C.E.levi i).datum.s ∉ parameterCenter (C.E.levi i).dual →
    let e := C.E.levi i
    let q := (stableTests e.Y.s (B i).Q).index
    let V := d i ⁻¹' {D.c}
    let Ω := d i ⁻¹' equisingularValues L D
    let K := equisingularNear e.Y.tests q V Ω
    let p := shalikaProjection e.Y.tests q V
    let S := properDatumIntegral C.invariant (C.E.ambient i) (C.stable i)
    let W := parabolicFibre U R laws.toDescentLaws
    ∀ h, WeightedExpansion e.Y.tests X.tests K U.index {U.c} S (S.comp p) h →
    let supported := fun δ => Germs.EllipticUnipotentStableGermSupport U W (h δ)
    (∀ δ ∈ stableGeom e.Y, S δ = -weightedDefect C (e.transfer.dualMap δ)) ∧
    (∀ᶠ δ in K, supported δ) ∧
    (∀ᶠ j in regularNear e.Y.tests q V ⊓ 𝓟 (q ⁻¹' Ω), supported (e.Y.tests.eval j)) ∧
    ∀ c ∈ V, ∀ᶠ a in 𝓝 c, a ∈ Ω → ∀ δ ∈ (B i).over a, supported δ

end Langlands.Stabilization.Ordinary.Local

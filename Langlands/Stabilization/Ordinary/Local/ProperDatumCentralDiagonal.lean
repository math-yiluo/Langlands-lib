import Langlands.Stabilization.Ordinary.Local.ProperDatumDiagonal
import Langlands.Stabilization.Ordinary.Local.ParabolicGermTests

/-! # The diagonal for a proper Levi datum on restricted tests -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Weighted.Expansions Langlands.Stabilization.Local.Twisted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The passage to (3.7) for a proper endoscopic datum of the Levi.
There is also a transferred coordinate formula in the finite source fibre. -/
def ProperDatumCentralDiagonalStatement : Prop :=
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
    ∀ (Q : GermPairDomain), LocalInductionHypotheses (GermPairAssertion Q) t L →
    ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    D.Expansion U (equisingularSupport L) C.invariant.integral (invariantMiddle m) g →
    ∀ i, (C.E.levi i).datum.s ∉ parameterCenter (C.E.levi i).dual →
    let e := C.E.levi i
    let q := (stableTests e.Y.s (B i).Q).index
    let V := d i ⁻¹' {D.c}
    let Ω := d i ⁻¹' equisingularValues L D
    let K := equisingularNear e.Y.tests q V Ω
    let p := shalikaProjection e.Y.tests q V
    let S := properDatumIntegral C.invariant (C.E.ambient i) (C.stable i)
    let A₀ := C.E.ambient i
    ∀ (T h : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A₀.E.target j).Y.tests),
    TargetGermCharts U A₀.E.entry K (fun j => (C.stable i j).exists_extend.choose) T h →
    ProperDatumGermRows m A₀ (C.stable i) K p T →
    let F₀ := regularNear e.Y.tests q V
    let W := geometricAt e.Y.tests F₀
    let F₁ := F₀ ⊓ 𝓟 (q ⁻¹' Ω)
    let r := e.Y.tests.eval
    let τ := e.transfer.dualMap
    FiniteDimensional ℂ D.distributions ∧ W = (⨆ c : V, (B i).over c.val) ∧
    ∃ ε : X.tests.Q →ₗ[ℂ] e.Y.tests.Test, ∀ f : X.tests.Q,
      (∀ δ ∈ W, δ (e.Y.tests.classOf (ε f)) = S δ f) ∧
      (f ∈ Germs.locallyCuspidal U →
        (∀ᶠ δ in K, properDatumGerm g A₀ h δ f = 0 ∧
          S δ f = S (p δ) f ∧ S δ f = δ (e.Y.tests.classOf (ε f))) ∧
        (∀ c ∈ V, ∀ᶠ a in 𝓝 c, a ∈ Ω → ∀ δ ∈ (B i).over a,
          S δ f = δ (e.Y.tests.classOf (ε f))) ∧
        (∀ (J' : Type w) [Fintype J'] (b : Module.Basis J' ℂ W),
          ∀ᶠ j in F₁, S (r j) f = ∑ k, rowGermCoord b (p (r j)) k * S (b k).val f) ∧
        (∀ (J' : Type w) [Fintype J'] (b : Module.Basis J' ℂ D.distributions),
          ∀ᶠ δ in K, S δ f = ∑ k, rowGermCoord b (D.ordinary (τ δ)) k *
            (-weightedDefect C (b k).val f)) ∧
        (Detects e.Y.tests F₀ (q ⁻¹' Ω) → ∀ u : e.Y.tests.Q,
          (∀ᶠ j in F₁, r j u = S (r j) f) ↔ ∀ δ ∈ W, δ u = S δ f))

end Langlands.Stabilization.Ordinary.Local

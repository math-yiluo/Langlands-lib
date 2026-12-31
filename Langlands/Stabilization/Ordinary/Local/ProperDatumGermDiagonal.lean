import Langlands.Stabilization.Ordinary.Local.ProperDatumDiagonal
import Langlands.Stabilization.Ordinary.Local.IndividualGermComparison

/-! # Pullback of the invariant diagonal to a proper datum -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- Given the invariant diagonal and transfer on the germ filters, (3.7)
holds on all tests for a proper datum. Any expansion as in (3.5)–(3.6)
with these lower terms has zero top germ. -/
def ProperDatumGermDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (U : GermCentre X) (B : C.E.Fibres) (d : ∀ i, (B i).T → D.param.T),
    t.Inner →
    (∀ f : X.tests.Q, ∀ᶠ δ in D.near (equisingularSupport L),
      weightedDefect C δ f = weightedDefect C (D.ordinary δ) f) →
    (∀ i, FibreGermMap D (C.E.levi i) (B i) (d i)) → RationalGermCuts L D →
    ∀ i, (C.E.levi i).datum.s ∉ parameterCenter (C.E.levi i).dual →
    let e := C.E.levi i
    let A := C.E.ambient i
    let q := (stableTests e.Y.s (B i).Q).index
    let V := d i ⁻¹' {D.c}
    let Ω := d i ⁻¹' equisingularValues L D
    let K := equisingularNear e.Y.tests q V Ω
    let p := shalikaProjection e.Y.tests q V
    let S := properDatumIntegral C.invariant A (C.stable i)
    let expands := WeightedExpansion e.Y.tests X.tests K U.index {U.c} S (S.comp p)
    let H := regularNear e.Y.tests q V
    let W := geometricAt e.Y.tests H
    let R := H ⊓ 𝓟 (q ⁻¹' Ω)
    let r := e.Y.tests.eval
    let τ := e.transfer.dualMap
    expands 0 ∧
    (∀ l, expands l → ∀ᶠ δ in K, l δ = 0) ∧
    (∀ (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
      (h : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A.E.target j).Y.tests),
      expands (properDatumGerm g A h) →
      IndividualFibreAgreement L D e (B i) (d i)
        (endoscopicWeighted (fun j => (A.E.entry j).entry) (matrixCenterIndex e.datum) h) g) ∧
    W = (⨆ c : V, (B i).over c.val) ∧
    ∃ ε : X.tests.Q →ₗ[ℂ] e.Y.tests.Test, ∀ f : X.tests.Q,
      let v := e.Y.tests.classOf (ε f)
      (∀ δ ∈ W, δ v = S δ f) ∧
      (∀ᶠ δ in K, S δ f = S (p δ) f ∧ S δ f = δ v) ∧
      (∀ c ∈ V, ∀ᶠ a in 𝓝 c, a ∈ Ω → ∀ δ ∈ (B i).over a, S δ f = δ v) ∧
      (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ W),
        ∀ᶠ j in R, S (r j) f = ∑ k, rowGermCoord b (p (r j)) k * S (b k).val f) ∧
      (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ D.distributions),
        ∀ᶠ δ in K, S δ f = ∑ k, rowGermCoord b (D.ordinary (τ δ)) k *
          (-(weightedDefect C (b k).val f))) ∧
      (Detects e.Y.tests H (q ⁻¹' Ω) → ∀ u : e.Y.tests.Q,
        (∀ᶠ j in R, r j u = S (r j) f) ↔ ∀ δ ∈ W, δ u = S δ f)

end Langlands.Stabilization.Ordinary.Local

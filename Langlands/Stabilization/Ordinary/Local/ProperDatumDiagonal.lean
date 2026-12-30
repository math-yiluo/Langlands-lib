import Langlands.Stabilization.Ordinary.Local.ProperDatumEllipticSupport

/-! # The stable diagonal on an individual proper Levi datum -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

/-- The singular stable diagonal, a linear representative on the auxiliary
group and recovery on a detecting locus in (3.7). -/
def ProperDatumDiagonalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (D : GermCentre M) (i : C.E.Idx),
    t.Inner → (C.E.levi i).datum.s ∉ parameterCenter (C.E.levi i).dual →
    let e := C.E.levi i
    ∀ (P : StableFibres e.Y) (d : P.T → D.param.T), FibreGermMap D e P d →
    let A := e.Y.tests
    let q := (stableTests e.Y.s P.Q).index
    let V := d ⁻¹' {D.c}
    let Ω := d ⁻¹' equisingularValues L D
    let H := regularNear A q V
    let B := geometricAt A H
    let R := H ⊓ 𝓟 (q ⁻¹' Ω)
    let K := equisingularNear A q V Ω
    let p := shalikaProjection A q V
    let S := properDatumIntegral C.invariant (C.E.ambient i) (C.stable i)
    B = (⨆ c : V, P.over c.val) ∧
    ∃ ε : X.tests.Q →ₗ[ℂ] A.Test, ∀ f : X.tests.Q,
      (∀ δ ∈ B, δ (A.classOf (ε f)) = S δ f) ∧
      ∀ (U : GermCentre X) (h : Dist A →ₗ[ℂ] Dist X.tests),
        WeightedExpansion A X.tests K U.index {U.c} S (S.comp p) h →
        (∀ᶠ δ in K, h δ f = 0) →
        (∀ᶠ δ in K, S δ f = S (p δ) f ∧ S δ f = δ (A.classOf (ε f))) ∧
        (∀ c ∈ V, ∀ᶠ a in 𝓝 c, a ∈ Ω → ∀ δ ∈ P.over a, S δ f = δ (A.classOf (ε f))) ∧
        (∀ (J : Type w) [Fintype J] (b : Module.Basis J ℂ B),
          ∀ᶠ j in R, S (A.eval j) f =
            ∑ k, rowGermCoord b (p (A.eval j)) k * S (b k).val f) ∧
        (Detects A H (q ⁻¹' Ω) → ∀ u : A.Q,
          (∀ᶠ j in R, A.eval j u = S (A.eval j) f) ↔ ∀ δ ∈ B, δ u = S δ f)

end Langlands.Stabilization.Ordinary.Local

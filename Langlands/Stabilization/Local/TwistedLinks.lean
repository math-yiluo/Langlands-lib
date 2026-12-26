import Langlands.Stabilization.Local.TwistedMap
import Langlands.Stabilization.Local.EndoscopicLink
import Langlands.Stabilization.Local.WeightedDifference

/-! # Compact link expansions at common regular twisted points -/

noncomputable section
open Classical Finset
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]

/-- Ordinary compact recursions and the compact forms on the Levi
transfer data of the given weighted comparison. -/
structure LinkData (C : ComparisonInputs t L) (D : N → LeviChart.{0,0,0}) where
  top : X.tests.Q ≃ₗ[ℂ] (D ⊤).orb.compact.Q
  bottom : (sourceChart M).almost.Q ≃ₗ[ℂ] (D ⊥).orb.almost.Q
  sys : CompactSystem (fun l => (D l).orb.compact)
  J : L.L.regular → ∀ g, (D g).orb.compact.Test →ₗ[ℂ] ℂ
  cI : L.L.regular → Row (fun l => (D l).orb.compact) ℂ
  recursion : ∀ p, sys.Recursion (J p) (cI p)
  φ : ∀ l g, (D g).orb.compact.Test →ₗ[ℂ] (D l).orb.almost.Q
  off : ∀ l g, ¬ l ≤ g → φ l g = 0
  θ : ∀ l, Row (fun g => (D g).orb.compact) (D l).orb.almost.Q
  theta : ∀ l, sys.Recursion (φ l) (θ l)
  diagonal : θ ⊤ ⊤ = (D ⊤).orb.ofCompact
  I : ∀ l, L.L.regular → Module.Dual ℂ (D l).orb.almost.Q
  invariant : ∀ p g f, J p g f = ∑ l ∈ univ.filter (· ≤ g), I l p (φ l g f)
  individual : ∀ i, Dist (C.E.levi i).Y.tests →ₗ[ℂ] Dist X.tests
  cIE : Dist M.tests →ₗ[ℂ] Dist X.tests
  computes : Computes (fun i => (C.E.levi i).entry) (fun i => stableGeom (C.E.levi i).Y)
    individual cIE
  θE : ∀ l, (D ⊤).orb.compact.Q →ₗ[ℂ] (D l).orb.almost.Q
  diagonalE : θE ⊤ = (D ⊤).orb.ofCompact
  IE : ∀ l, Dist M.tests →ₗ[ℂ] Module.Dual ℂ (D l).orb.almost.Q
  single : ∀ f : X.tests.Q, ∀ i, ∀ d ∈ stableGeom (C.E.levi i).Y,
    let Q := fun l => IE l ((C.E.levi i).entry.transfer.dualMap d)
    let v := fun l => θE l (top f)
    Nonempty (LinkExpansion.Principal.{0,0,0,0,0} (individual i d f) Q v) ∨
      LinkExpansion.Transferred.{0,0,0,0,0,0,0,0,0,0} (W := WeilAt F) (individual i) d f Q v
  proper : ∀ l, l ≠ ⊤ → ∀ p : L.L.regular, IE l (M.tests.eval p.val) = I l p
  above : ∀ l, l ≠ ⊥ → θE l = θ l ⊤
  atBottom : ∀ p : L.L.regular, ∀ a, I ⊥ p (bottom a) = (sourceChart M).almost.eval p.val a
  atTop : ∀ p : L.L.regular, ∀ f,
    I ⊤ p ((D ⊤).orb.ofCompact (top f)) = C.invariant.integral (M.tests.eval p.val) f
  atTopE : ∀ p : L.L.regular, ∀ f,
    IE ⊤ (M.tests.eval p.val) ((D ⊤).orb.ofCompact (top f)) =
      C.E.integral C.stable (M.tests.eval p.val) f

namespace LinkData
variable {C : ComparisonInputs t L} {D : N → LeviChart.{0,0,0}} (S : LinkData C D)

def ordinaryTheta : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q :=
  S.bottom.symm.toLinearMap.comp ((S.θ ⊥ ⊤).comp S.top.toLinearMap)

def endoscopicTheta : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q :=
  S.bottom.symm.toLinearMap.comp ((S.θE ⊥).comp S.top.toLinearMap)

end LinkData

def TwistedLinksStatement : Prop :=
  SourceStabilityLaws.{0} → CompactSystem.LinkStatement.{0,0,0,0} →
  LinkExpansion.EndoscopicLinkStatement.{0,0,0,0,0,0,0,0,0,0,0} →
  LinkPair.WeightedDifferenceStatement.{0,0,0,0,0,0} → OrbitalChart.CompactClassStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {D : N → LeviChart.{0,0,0}} (S : LinkData C D) (p : L.L.regular) (f : X.tests.Q),
    regularRow C f p =
      S.cIE (M.tests.eval p.val) f - S.cI p ⊤ (S.top f) +
        (sourceChart M).almost.eval p.val ((S.ordinaryTheta - S.endoscopicTheta) f)

end Langlands.Stabilization.Local.Twisted

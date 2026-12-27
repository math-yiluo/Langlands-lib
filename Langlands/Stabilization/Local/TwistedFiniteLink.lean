import Langlands.Stabilization.Local.TwistedInvariant
import Langlands.Stabilization.Local.TwistedPatching
import Langlands.Stabilization.Local.Weighted.MeasuredSpanningStatement
import Langlands.Stabilization.Local.Weighted.LeviHeightStatement

/-! # One stable parameter cutoff for all the ordinary and compact rows -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis CompactSystem
open Weighted.PerturbationTransport
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

/-- Keep one component per projected height, including when several stable
parameters have the same image. The result is a compact class in `X`. -/
def StableCoordinates.restrictTo (A : StableCoordinates M) (L : SourceLevi X M)
    (s : Finset A.param.T) (q : (sourceChart X).almost.Q) : X.tests.Q :=
  ∑ a ∈ s.image (leviHeight L.L ∘ A.height), (sourceChart X).component a q

def TwistedFiniteLinkStatement : Prop :=
  MeasuredSpanningLaws.{w,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    (A : StableCoordinates M) (P : PointMeasures D),
    (∀ x, ‖(M.D.ω x : ℂ)‖ = 1) → (∀ g p x, Nonempty (Alignment D g p x)) →
    P.Presentation ∧ ∀ {S : CompactSystem (fun g => (G g).tests)}
      {H : PointLaws D S} (B : OrdinaryMaps H),
    ∃ I, B.IsInvariant P I ∧ (∀ I', B.IsInvariant P I' → I' = I) ∧
    ∀ d Ω, Carried (M := M) d Ω →
      (A.param.P.value '' Ω).Finite ∧
      ∀ s : Finset A.param.T, A.param.P.value '' Ω ⊆ ↑s →
      let eval := fun g (q : (sourceChart (G g)).almost.Q) =>
        I g d ((sourceChart (G g)).ofCompact (A.restrictTo (L g) s q))
      (∀ g q, I g d q = eval g q) ∧
      (∀ g f, P.weighted g d f = ∑ l ∈ Finset.univ.filter (· ≤ g), eval l (B.φ l g f)) ∧
      ∀ g x, P.compact S g d x =
        ∑ l ∈ Finset.univ.filter (· ≤ g), eval l (S.compactTheta (B.φ l) g x)

end Langlands.Stabilization.Local.Twisted

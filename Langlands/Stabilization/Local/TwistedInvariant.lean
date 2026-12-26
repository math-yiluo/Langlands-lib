import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Stabilization.Local.Weighted.HeightRecursionStatement

/-! # Ordinary invariant rows and the compact theta link on geometric inputs -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)}

/-- Ordinary maps on the same levels as the measured compact recursion. -/
structure OrdinaryMaps (H : PointLaws D S) where
  φ : ∀ l g, (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q
  off : ∀ l g, ¬l ≤ g → φ l g = 0
  diagonal : ∀ g f, φ g g f = (sourceChart (G g)).ofCompact ((G g).tests.classOf f)
  conjugation : ∀ l, S.Conjugation (φ l) H.δ H.q
  cut : ∀ l g, l < g → (chart (G l)).AlmostHeight (chart (G g)) (H.project l g) (φ l g)

namespace OrdinaryMaps
variable {H : PointLaws D S} (A : OrdinaryMaps H)

/-- The ordinary maps with the diagonal removed, as used in II.1.6. -/
def lower (l g : N) : (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q :=
  if l = g then 0 else A.φ l g

/-- Finite height dependence and the invariant recursion at every level. -/
def IsInvariant (P : PointMeasures D)
    (I : ∀ l, sourceGeom M →ₗ[ℂ] Module.Dual ℂ (sourceChart (G l)).almost.Q) : Prop :=
  ∀ g, WeightedRow (fun i => chart (G i)) P.weighted A.lower I g

end OrdinaryMaps

def TwistedInvariantStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    P.Presentation → ∀ {S : CompactSystem (fun g => (G g).tests)}
      {H : PointLaws D S} (A : OrdinaryMaps H),
    ∃ I, A.IsInvariant P I ∧ (∀ I', A.IsInvariant P I' → I' = I) ∧
      (∀ p g x, I g (P.generator p) x =
        I g (P.generator p) ((sourceChart (G g)).ofCompact
          ((sourceChart (G g)).component (imageHeight L p g) x))) ∧
      (∀ d g f, P.weighted g d f =
        ∑ l ∈ Finset.univ.filter (· ≤ g), I l d (A.φ l g f)) ∧
      ∀ d g x, P.compact S g d x =
        ∑ l ∈ Finset.univ.filter (· ≤ g), I l d (S.compactTheta (A.φ l) g x)

end Langlands.Stabilization.Local.Twisted

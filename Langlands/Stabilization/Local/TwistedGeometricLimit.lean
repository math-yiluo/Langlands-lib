import Langlands.Stabilization.Local.TwistedFaceLimit
import Langlands.Stabilization.Local.TwistedGeometric

/-! # Uniform perturbation estimates on finite geometric presentations -/

noncomputable section
open Filter Topology Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M}

namespace FaceSystem
variable (R : FaceSystem.{w} L)

def totalError (a : rationalPoints M.G →₀ ℂ) (t : ∀ p, R.Parameters p) : ℝ :=
  ∑ p ∈ a.support, ‖a p‖ * R.error p (t p)

def totalApproximation (S : CompactSystem (fun g => (G g).tests))
    (u : ∀ g, (G g).tests.Q → (G g).tests.Test)
    (a : rationalPoints M.G →₀ ℂ) (t : ∀ p, R.Parameters p) (g : N) (x : (G g).tests.Q) : ℂ :=
  ∑ p ∈ a.support, a p * R.approximate S u p (t p) g x

end FaceSystem

def TwistedGeometricLimitStatement : Prop :=
  ModifiedDistributionLaws.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} (R : FaceSystem.{w} L)
    (h : ∀ p g, (R.A p g).Converges (R.Q p g)) (P : PointMeasures (R.family h)),
    P.Presentation → ∀ (S : CompactSystem (fun g => (G g).tests)), PointLaws (R.family h) S →
    ∀ g x, ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
    ∀ (u : ∀ k, (G k).tests.Q → (G k).tests.Test),
      (∀ k y, (G k).tests.classOf (u k y) = y) →
    ∀ (K : Finset (rationalPoints M.G)) {I : Type z} (l : Filter I)
      (t : I → ∀ p, R.Parameters p),
      (∀ p ∈ K, ∀ k, Tendsto (fun i => t i p k) l (𝓝[(R.A p k).directions] 1)) →
      (∀ a : rationalPoints M.G →₀ ℂ, a.support ⊆ K →
        Tendsto (fun i => R.totalError a (t i)) l (𝓝 0) ∧
        Tendsto (fun i => R.totalApproximation S u a (t i) g x) l
          (𝓝 (P.compact S g (P.combine a) x))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ a : rationalPoints M.G →₀ ℂ, a.support ⊆ K →
        ‖P.compact S g (P.combine a) x - R.totalApproximation S u a (t i) g x‖ ≤
          c * R.totalError a (t i) ∧
        ∀ O, Carried (M := M) (P.combine a) O →
          Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) →
          ‖R.totalApproximation S u a (t i) g x‖ ≤ c * R.totalError a (t i)

end Langlands.Stabilization.Local.Twisted

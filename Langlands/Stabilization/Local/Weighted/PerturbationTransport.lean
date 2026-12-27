import Langlands.Stabilization.Local.Weighted.OrbitTransport

/-! # Compatibility of the central perturbations at two conjugate points -/

noncomputable section
open Classical Filter Topology
namespace Langlands.Stabilization.Local.Weighted.PerturbationTransport
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M X : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}

/-- Read the bottom measures from row `g`. Coherence preserves the bottom integral. -/
def atRow (P : PointMeasures D) (g : N) : PointMeasures D where
  reference := g
  m := P.m
  transport := P.transport
  integrable := P.integrable
  kernel := P.kernel
  coherent p k f := (P.coherent p k f).trans (P.coherent p g f).symm

/-- Match the two general-position filters, the central translations and the
individual Levi weights and modified coefficients. -/
structure Alignment (D : PointFamily.{w} L) (g : N) (p x : rationalPoints M.G) where
  parameter : Torus F (D.A p g).T → Torus F (D.A ((rationalTwist M.α).conj x p) g).T
  approach : Tendsto parameter (𝓝[(D.A p g).directions] 1)
    (𝓝[(D.A ((rationalTwist M.α).conj x p) g).directions] 1)
  levi : leviSpaces (D.A p g).R (D.A p g).a ≃
    leviSpaces (D.A ((rationalTwist M.α).conj x p) g).R (D.A ((rationalTwist M.α).conj x p) g).a
  jordan : (D.A ((rationalTwist M.α).conj x p) g).jordan.s =
    (rationalTwist M.α).conj x (D.A p g).jordan.s
  weight : ∀ l y, (D.A ((rationalTwist M.α).conj x p) g).D.weight (levi l) y =
    (D.A p g).D.weight l y
  central : ∀ᶠ t in 𝓝[(D.A p g).directions] 1,
    (D.A ((rationalTwist M.α).conj x p) g).D.cen (parameter t) = (D.A p g).D.cen t
  coefficients : ∀ᶠ t in 𝓝[(D.A p g).directions] 1, ∀ l,
    let q := (rationalTwist M.α).conj x p
    let A := D.A p g
    let B := D.A q g
    leviCorrection B.R B.a (levi l).val (B.modifiedFamily (D.Q q g) (parameter t)) =
      leviCorrection A.R A.a l.val (A.modifiedFamily (D.Q p g) t)

end Langlands.Stabilization.Local.Weighted.PerturbationTransport

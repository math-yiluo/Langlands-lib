import Langlands.Stabilization.Local.Weighted.NestedHeights

/-! # Compatible systems of perturbations over all source points -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local Twisted GMFamily PerturbedRows
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

/-- The invariant row and its fixed list of proper Levis are independent
of the source point. The perturbation chart and scale may vary. -/
structure PerturbationSystem (L : SourceLevi X M) where
  I : InvariantInputs L
  d : rationalPoints M.G → sourceGeom M
  A : ∀ p, PointPerturbation.{w} L p
  Q : ∀ p, ArthurCorrection (A p).jordan (A p).R (A p).a
  B : ∀ p, PerturbedRows (A p) I
  r : ∀ p, Torus F (A p).T → ℝ

namespace PerturbationSystem
variable {L : SourceLevi X M} (G : PerturbationSystem.{w} L) (p : rationalPoints M.G)

abbrev approach := 𝓝[(G.A p).directions] (1 : Torus F (G.A p).T)

abbrev indices := leviSpaces (G.A p).R (G.A p).a

def coeff (t : Torus F (G.A p).T) (l : G.indices p) :=
  leviCorrection (G.A p).R (G.A p).a l.val ((G.A p).modifiedFamily (G.Q p) t)

/-- Rate at a single point for the actual modified noninvariant sum. -/
def NoninvariantRate (s : ℝ) : Prop :=
  ∀ f : X.tests.Test, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in G.approach p,
    ‖(G.A p).modifiedValue (G.Q p) f - correctedSum (G.A p).R (G.A p).a
      ((G.A p).modifiedFamily (G.Q p)) ((G.A p).level f) t‖ ≤ c * G.r p t ^ s

/-- Conditions local to one ambient Levi. Only the noninvariant bound
is required uniformly in the point. -/
def LocalBounds : Prop :=
  (∃ s : ℝ, 0 < s ∧ ∀ p, G.NoninvariantRate p s) ∧
  ∀ p, let A := G.A p
       let B := G.B p
       Carried (M := M) (G.d p) (pointOrbit M p) ∧
       (∀ f, G.I.J (G.d p) f = A.modifiedValue (G.Q p) f) ∧
       Tendsto (G.r p) (G.approach p) (𝓝 0) ∧ (∀ᶠ t in G.approach p, 0 ≤ G.r p t) ∧
       B.Restrictions ∧ (∀ k, PointHeight (B.base k) (G.d p) p) ∧
       (∀ᶠ t in G.approach p, ∀ l k h, PointHeight (B.branch l k h) (B.translated l t)
         ((B.lower l).L.chart.j (A.D.cen t * p))) ∧
       (∀ f : X.tests.Test, ∀ᶠ t in G.approach p, ∀ l,
         (B.ambient l).J (B.translated l t) f = A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l)

abbrev incident (k : G.I.Λ) := {l : G.indices p // k ∈ Set.range ((G.B p).index l)}

/-- Passage to the proper Levi `k`. Match precisely the incident indices,
their correction coefficients, compact rows and geometric inputs. The
comparison constant for the two scales is allowed to depend on the point. -/
def Restricts (k : G.I.Λ) (H : PerturbationSystem.{w} (G.I.levis k).lower) : Prop :=
  ∀ p, let B := G.B p
       (B.base k).row (G.d p) = H.I.row (H.d p) ∧
       ∃ (a : Torus F (G.A p).T → Torus F (H.A p).T) (K : ℝ)
         (e : G.incident p k ≃ H.indices p)
         (T : ∀ i : G.incident p k, sourceGeom (B.Z i.val) →ₗ[ℂ] sourceGeom ((H.B p).Z (e i))),
         Tendsto a (G.approach p) (H.approach p) ∧ 0 < K ∧
         (∀ i z, (B.branch i.val k i.property).row z = ((H.B p).ambient (e i)).row (T i z)) ∧
         ∀ᶠ t in G.approach p, H.r p (a t) ≤ K * G.r p t ∧ ∀ i,
           G.coeff p t i.val = H.coeff p (a t) (e i) ∧
           T i (B.translated i.val t) = (H.B p).translated (e i) (a t)

/-- Finite descent through all proper Levis. The certificate at each node
contains local noninvariant estimates and no invariant error estimate. -/
inductive FiniteDescent {M : SourceSpace F} : ∀ {X : SourceSpace F} {L : SourceLevi X M},
    PerturbationSystem.{w} L → Prop where
  | step {X : SourceSpace F} {L : SourceLevi X M} (G : PerturbationSystem.{w} L)
      (localBounds : G.LocalBounds)
      (H : ∀ k, PerturbationSystem.{w} (G.I.levis k).lower)
      (matchesLevi : ∀ k, G.Restricts k (H k))
      (lower : ∀ k, FiniteDescent (H k)) : FiniteDescent G

end PerturbationSystem
end Langlands.Stabilization.Local.Weighted

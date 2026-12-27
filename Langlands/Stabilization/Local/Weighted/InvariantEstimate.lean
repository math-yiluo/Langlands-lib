import Langlands.Stabilization.Local.TwistedGeometric

/-! # Perturbations of the compact recursion on nested Levi spaces -/

noncomputable section
open Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {p : rationalPoints M.G}

/-- Incidence data for II.1.7. The ambient row at a larger Levi has its
own list of proper intermediate Levis. Index these in the original list
by equality of the images of the twisted spaces. -/
structure PerturbedRows (A : PointPerturbation.{w} L p) (I : InvariantInputs L) where
  Z : leviSpaces A.R A.a → SourceSpace F
  upper : ∀ l, SourceLevi X (Z l)
  lower : ∀ l, SourceLevi (Z l) M
  group : ∀ l m, (upper l).L.chart.i ((lower l).L.chart.i m) = L.L.chart.i m
  space : ∀ l m, (upper l).L.chart.j ((lower l).L.chart.j m) = L.L.chart.j m
  larger : ∀ l, Set.range (upper l).L.chart.j =
    Set.range ((A.D.larger l).heights.parabolic (A.D.larger l).heights.base).chart.j
  translated : ∀ l, Torus F A.T → sourceGeom (Z l)
  carried : ∀ᶠ t in 𝓝[A.directions] 1, ∀ l, Carried (M := Z l) (translated l t)
    (pointOrbit (Z l) ((lower l).L.chart.j (A.D.cen t * p)))
  ambient : ∀ l, InvariantInputs (upper l)
  index : ∀ l, (ambient l).Λ → I.Λ
  image : ∀ l j, Set.range ((ambient l).levis j).upper.L.chart.j =
    Set.range (I.levis (index l j)).upper.L.chart.j
  base : ∀ k, InvariantInputs (I.levis k).lower
  middle : ∀ l k, k ∈ Set.range (index l) → SourceLevi (I.levis k).Y (Z l)
  compose : ∀ l k h z, (I.levis k).upper.L.chart.j ((middle l k h).L.chart.j z) =
    (upper l).L.chart.j z
  branch : ∀ l k h, InvariantInputs (middle l k h)

namespace PerturbedRows
variable {A : PointPerturbation.{w} L p} {I : InvariantInputs L} (B : PerturbedRows A I)

/-- One compact component of the almost compact spectral restriction,
independent of the perturbation parameter. -/
def slice (I : InvariantInputs L) (p : rationalPoints M.G) (k : I.Λ) (f : X.tests.Test) :=
  (sourceChart (I.levis k).Y).component
    ((twistedHeight (I.levis k).Y.α).height ((I.levis k).lower.L.chart.j p)) (I.φ k f)

/-- Extend the proper term by zero for a Levi not containing the larger Levi. -/
def term (l : leviSpaces A.R A.a) (k : I.Λ) (t : Torus F A.T) (x : (I.levis k).Y.tests.Q) : ℂ :=
  if h : k ∈ Set.range (B.index l) then (B.branch l k h).row (B.translated l t) x else 0

/-- Compatibility of noninvariant integrals at the perturbations and of
both lower rows with evaluation on the fixed height component. -/
def Compatible (d : sourceGeom M) : Prop :=
  (∀ k f, I.lower k d (I.φ k f) = (B.base k).row d (slice I p k f)) ∧
  ∀ f : X.tests.Test, ∀ᶠ t in 𝓝[A.directions] 1, ∀ l,
    (B.ambient l).J (B.translated l t) f = A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l ∧
    ∀ j, (B.ambient l).lower j (B.translated l t) ((B.ambient l).φ j f) =
      B.term l (B.index l j) t (slice I p (B.index l j) f)

variable (Q : ArthurCorrection A.jordan A.R A.a)

/-- The sum on the right of II.1.7(2). -/
def approximation (f : X.tests.Test) (t : Torus F A.T) : ℂ :=
  ∑ l : leviSpaces A.R A.a, leviCorrection A.R A.a l.val (A.modifiedFamily Q t) *
    (B.ambient l).row (B.translated l t) (X.tests.classOf f)

/-- The corresponding sum for a fixed proper Levi, on its compact quotient. -/
def proper (k : I.Λ) (x : (I.levis k).Y.tests.Q) (t : Torus F A.T) : ℂ :=
  ∑ l : leviSpaces A.R A.a, leviCorrection A.R A.a l.val (A.modifiedFamily Q t) *
    B.term l k t x

end PerturbedRows
end Langlands.Stabilization.Local.Weighted

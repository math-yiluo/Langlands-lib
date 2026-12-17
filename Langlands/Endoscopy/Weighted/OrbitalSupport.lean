import Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTests
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Local orbital quotients and support on semisimple fibers -/

noncomputable section
open Filter Topology MulAction
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v s

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

/-- A presentation of the orbital quotient on locally constant compactly supported tests.
`p` records the class of a regular index and `π` is the class map on all points. -/
structure OrbitalSpace (A : Tests.{u,v}) {Y : Type s} [TopologicalSpace Y] (p : A.Index → Y) where
  G : Type u
  [group : Group G]
  [topG : TopologicalSpace G]
  [nonarch : NonarchimedeanGroup G]
  [locG : LocallyCompactSpace G]
  [sigmaG : SigmaCompactSpace G]
  X : Type u
  [topX : TopologicalSpace X]
  [t2X : T2Space X]
  [locX : LocallyCompactSpace X]
  [disconnected : TotallyDisconnectedSpace X]
  [action : MulAction G X]
  [continuous : ContinuousSMul G X]
  π : X → Y
  cont : Continuous π
  invariant : ∀ (g : G) (x : X), π (g • x) = π x
  finite : ∀ c, (Quotient.mk (orbitRel G X) '' (π ⁻¹' {c})).Finite
  ω : G →* ℂˣ
  smooth : IsLocallyConstant ω
  test : SchwartzBruhat X →ₗ[ℂ] A.Q
  onto : Function.Surjective test
  transforms : ∀ (g : G) f,
    test (Hecke.TestFunction.pullback (Homeomorph.smul g) f) = (ω g : ℂ) • test f
  fiber : ∀ i (f : SchwartzBruhat X), (∀ x, π x = p i → f x = 0) → A.eval i (test f) = 0

attribute [instance] OrbitalSpace.group OrbitalSpace.topG OrbitalSpace.nonarch OrbitalSpace.locG
  OrbitalSpace.sigmaG OrbitalSpace.topX OrbitalSpace.t2X OrbitalSpace.locX
  OrbitalSpace.disconnected OrbitalSpace.action OrbitalSpace.continuous

/-- The pullback to test functions is supported on a finite union of rational orbits. -/
def OrbitalSpace.OnFiniteOrbits (P : OrbitalSpace A p) (τ : Dist A) : Prop :=
  ∃ s : Finset P.X, τ.comp P.test ∈ Distribution.supportedOn (⋃ x ∈ s, orbit P.G x)

/-- The ordinary or stable local dual over a finite family of classes. -/
def FiberSupportStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (S : Set Y), S.Finite → ∀ τ : Dist A,
      τ ∈ (⨆ c ∈ S, geometricAt A (classFilter p c)) ↔
        τ.comp P.test ∈ Distribution.supportedOn (P.π ⁻¹' S)

/-- The number of rational orbits bounds the dimension of the local quotient. -/
def FiberDimensionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (c : Y),
    FiniteDimensional ℂ (LocalTests A (classFilter p c)) ∧
    Module.finrank ℂ (LocalTests A (classFilter p c)) ≤
      (Quotient.mk (orbitRel P.G P.X) '' (P.π ⁻¹' {c})).ncard

/-- Compare the sum over all semisimple classes with the finite support definition. -/
def FiniteOrbitSupportStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (τ : Dist A),
    τ ∈ geometric A (classFilter p) ↔ P.OnFiniteOrbits τ

def OrbitalSupportStatement : Prop :=
  FiberSupportStatement.{u,v,s} ∧ FiberDimensionStatement.{u,v,s} ∧
    FiniteOrbitSupportStatement.{u,v,s}

end Langlands.Endoscopy.Weighted.OrbitalGerm

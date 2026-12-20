import Langlands.Endoscopy.Weighted.OrbitalSupport

/-! # Spanning the local orbital dual in the presence of a character -/

noncomputable section
open Set MulAction Langlands.HarmonicAnalysis

namespace Langlands.HarmonicAnalysis.Distribution

universe u v

/-- The obstruction detected by proportionality of compact open indicators.
For unitary characters this is triviality on the stabilizer. -/
def PositiveStabilizer {G : Type u} [Group G] {X : Type v} [MulAction G X]
    (ω : G →* ℂˣ) (x : X) : Prop :=
  ∀ g : G, g • x = x → ∃ q : ℚ, 0 < q ∧ (ω g : ℂ) = (q : ℂ)

/-- Necessary condition for an equivariant distribution on a single orbit. -/
def StabilizerPositivityStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsPretransitive G X] (ω : G →* ℂˣ), IsLocallyConstant ω →
    ∀ D : Distribution X, D ≠ 0 →
      (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) →
      ∀ x : X, PositiveStabilizer ω x

/-- A closed finite union of orbits. One needs a distribution meeting the
orbit only for those stabilizers that pass the positivity test. -/
def CharacterSpanningStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    (ω : G →* ℂˣ), IsLocallyConstant ω → ∀ Z : Set X, IsClosed Z →
    (∀ (g : G) (x : X), x ∈ Z → g • x ∈ Z) →
    (Quotient.mk (orbitRel G X) '' Z).Finite →
    ∀ V : Submodule ℂ (Distribution X),
      (∀ x ∈ Z, PositiveStabilizer ω x → ∃ L ∈ V,
        L ∈ supportedOn (closure (orbit G x)) ∧ x ∈ support L ∧
        ∀ g : G, pushforward (Homeomorph.smul g) L = (ω g : ℂ) • L) →
      ∀ D ∈ supportedOn Z, (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) →
        D ∈ V

end Langlands.HarmonicAnalysis.Distribution

namespace Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.SimultaneousTransfer

universe u v s

/-- Each relevant orbit in the fiber has a generator supported on its
closure whose pullback to test functions sees the orbit itself. -/
def OrbitalSpace.CoversFiber {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y]
    {p : A.Index → Y} (P : OrbitalSpace A p) (c : Y) (U : Set (Dist A)) : Prop :=
  ∀ x, P.π x = c → Distribution.PositiveStabilizer P.ω x → ∃ τ ∈ U,
    τ.comp P.test ∈ Distribution.supportedOn (closure (orbit P.G x)) ∧
    x ∈ Distribution.support (τ.comp P.test)

/-- The local span condition for equisingular orbital integrals and the global
membership condition for the shift recursion. -/
def OrbitalSpanningStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (U : Set (Dist A)),
    (∀ c, P.CoversFiber c U → geometricAt A (classFilter p c) ≤ Submodule.span ℂ U) ∧
    ((∀ c, P.CoversFiber c U) → ∀ τ, P.OnFiniteOrbits τ → τ ∈ Submodule.span ℂ U)

def TwistedSpanningStatement : Prop :=
  Distribution.StabilizerPositivityStatement.{u,v} ∧
    Distribution.CharacterSpanningStatement.{u,v} ∧ OrbitalSpanningStatement.{u,v,s}

end Langlands.Endoscopy.Weighted.OrbitalGerm

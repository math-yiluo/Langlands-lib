import Langlands.Analysis.Local.QuotientMass
import Langlands.Endoscopy.Weighted.TwistedSpanning
import Langlands.Endoscopy.Weighted.OrbitalSlices
import Langlands.Endoscopy.Weighted.WeightedShift

/-! # Orbital generators from convergent Haar quotient integrals -/

noncomputable section
open Filter Topology MeasureTheory MulAction Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted

universe u v s t l e

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}

namespace OrbitalGerm

/-- A presentation of the acting group allowing the actual Levi subgroup and
its quotient measures to be used without transporting the measures. -/
structure OrbitMeasure (P : OrbitalSpace A p) (x : P.X) where
  M : Type u
  [group : Group M]
  [top : TopologicalSpace M]
  [tg : IsTopologicalGroup M]
  e : M ≃* P.G
  cont : Continuous e
  Z : Subgroup M
  fixes : ∀ z : Z, e z.val • x = x
  [meas : MeasurableSpace (LeftQuotient Z)]
  [borel : BorelSpace (LeftQuotient Z)]
  ν : Measure (LeftQuotient Z)
  positive : ν.IsOpenPosMeasure
  scale : ℂ
  nonzero : scale ≠ 0

attribute [instance] OrbitMeasure.group OrbitMeasure.top OrbitMeasure.tg
  OrbitMeasure.meas OrbitMeasure.borel

namespace OrbitMeasure
variable {P : OrbitalSpace A p} {x : P.X} (L : OrbitMeasure P x)

def integrand (f : SchwartzBruhat P.X) (q : LeftQuotient L.Z) : ℂ :=
  f ((L.e q.out)⁻¹ • x) * (P.ω (L.e q.out) : ℂ)

def value (f : SchwartzBruhat P.X) : ℂ :=
  L.scale * ∫ q, L.integrand f q ∂L.ν

/-- Convergence and ordinary orbital density on tests in the kernel. -/
def Descends : Prop :=
  ∀ f, Integrable (L.integrand f) L.ν ∧ (P.test f = 0 → L.value f = 0)

def Represents (τ : Dist A) : Prop := ∀ f, τ (P.test f) = L.value f

end OrbitMeasure

/-- An open neighborhood on which the character is trivial along the orbit. -/
def OrbitNeighborhoodStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (x : P.X), (∀ g : P.G, g • x = x → P.ω g = 1) →
    ∃ U ∈ 𝓝 x, ∀ g : P.G, g • x ∈ U → P.ω g = 1

/-- Existence, uniqueness and support for each normalized orbital generator. -/
def OrbitValueStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (x : P.X) (L : OrbitMeasure P x),
    (∀ g : P.G, g • x = x → P.ω g = 1) → L.Descends →
    (∃! τ, L.Represents τ) ∧ ∀ τ, L.Represents τ →
      τ.comp P.test ∈ Distribution.supportedOn (closure (orbit P.G x)) ∧
      x ∈ Distribution.support (τ.comp P.test)

/-- Only the relevant orbits need integral formulas. -/
def OrbitalSpace.HasValues (P : OrbitalSpace A p) (c : Y) (U : Set (Dist A)) : Prop :=
  ∀ x, P.π x = c → (∀ g : P.G, g • x = x → P.ω g = 1) →
    ∃ L : OrbitMeasure P x, L.Descends ∧ ∀ τ, L.Represents τ → τ ∈ U

def ValueCoverageStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y] (p : A.Index → Y)
    (P : OrbitalSpace A p), (∀ g, ‖(P.ω g : ℂ)‖ = 1) →
    ∀ (c : Y) (U : Set (Dist A)), P.HasValues c U → P.CoversFiber c U

end OrbitalGerm

namespace Unramified
open OrbitalGerm

/-- Convergence, vanishing on the test kernel, and the defining ambient
integral at each relevant point. The connected centralizer and its measures
are shared with the Levi integral. -/
def LeviSlices.PointFormulas {R : Ordinary A} {P : OrbitalSpace A p}
    (D : LeviSlices.{u,v,s,e} R P) (F : Type t) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (Δ : Y → F) (y : Y) : Prop :=
  Function.Injective D.incl ∧ Continuous D.groupEquiv.symm ∧
  ∀ x, P.π x = y → (∀ g : P.G, g • x = x → P.ω g = 1) →
  ∃ (H : D.OrbitMeasures)
    (hZ : H.Z ≤ R.space.centralizer (D.incl x)) (hω : ∀ z : H.Z, D.ω z = 1)
    (L N : Type l) (_ : AddCommGroup L) (_ : Module F L) (_ : FiniteDimensional F L)
    (_ : AddCommGroup N) (_ : Module F N) (_ : FiniteDimensional F N)
    (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N),
    (1 - β.toLinearMap).det = Δ y ∧
    twistedDiscriminantFactor F α ≠ 0 ∧
    (∀ f, Integrable (D.leviOrbit H x f) H.νM ∧
      (P.test f = 0 → ∫ q, D.leviOrbit H x f q ∂H.νM = 0)) ∧
    ∀ τ : Dist A, (∀ f, τ (P.test f) =
      (twistedDiscriminantFactor F α : ℂ) * ∫ q, D.leviOrbit H x f q ∂H.νM) →
    let φ := twistedIntegrand R.space (D.incl x) H.Z hZ D.ω hω
      (R.coset.indicator fun _ => 1) (fun g => twistedWeight D.Φ D.a (D.height g))
      (fun z g => by simpa using D.invariant ⟨z.val, H.sub z.property⟩ g 1 (one_mem _))
    StronglyMeasurable φ ∧ Integrable φ H.νG ∧
    R.r τ = (twistedDiscriminantFactor F (α.prodCongr β) : ℂ) * ∫ q, φ q ∂H.νG

/-- Application to the two generator hypotheses for the ordinary forms. -/
def GeneratorCoverageStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p), (∀ g, ‖(P.ω g : ℂ)‖ = 1) →
    (∀ (I : Type) [Fintype I] (S : Finset (I → ℤ)) (W : WeightedDescent A S),
      (∀ c, P.HasValues c W.generators) → ∀ γ, P.OnFiniteOrbits γ → γ ∈ W.space) ∧
    (∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (R : Ordinary A) (D : LeviSlices.{u,v,s,e} R P)
      (Δ : Y → F) (c : Y), D.PointFormulas.{u,v,s,t,l,e} F Δ c →
      geometricAt A (classFilter p c) ≤ Submodule.span ℂ {τ | D.Orbital.{u,v,s,e,t,l} F Δ c τ})

def OrbitValuesStatement : Prop :=
  OrbitNeighborhoodStatement.{u,v,s} ∧ OrbitValueStatement.{u,v,s} ∧
    ValueCoverageStatement.{u,v,s} ∧ GeneratorCoverageStatement.{u,v,s,t,l,e}

end Unramified
end Langlands.Endoscopy.Weighted

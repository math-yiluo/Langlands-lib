import Langlands.Endoscopy.CoTempered.ArthurAdjoint
import Langlands.Endoscopy.CoTempered.ReflectedDenominators

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.LiteralInverse
open GenericIntertwining MeasureTheory ReflectionAdjoint MaximalReflection
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Filter _root_.Topology
open scoped ComplexConjugate

universe u g r v t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)

abbrev flipLine : Series.{g,r,0} ℂ K := { A with χ := fun s => A.χ (-s) }

set_option maxHeartbeats 1600000 in
/-- An entry with the indicated integral on an open part of the chamber,
whose left translate has a common denominator in compact charts. -/
def Entry (x : Lift A.D A.D)
    [MeasurableSpace (WeylQuotient A.D.N x.pullback.N 1)]
    (ν : Measure (WeylQuotient A.D.N x.pullback.N 1)) (U : Set ℂ) (mA κ : ℂ → ℂ)
    (B : ∀ s, SameLeviFamily A.D.M (A.family s)) : Prop :=
  A.ClearedValues (A.translate x) (fun s => x.normalizedOperator (A.family s) (B s) (κ s)) ∧
  ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
    ∀ s ∈ V, ∃ J : (A.D.ind (A.family s)).IntertwiningMap
        (x.pullback.toParabolic.ind (A.family s)),
      A.D.toLevi.Realizes x.pullback (A.family s) ν J ∧
        ∀ f, B s A.D.toLevi x.pullback f = mA s • J f

set_option maxHeartbeats 1600000 in
/-- A Weyl family on a half-plane, comparable with any continued same-Levi
entry having the prescribed integral there. -/
def Chamber (x : Lift A.D A.D) [MeasurableSpace x.domain]
    [MeasurableSpace (WeylQuotient A.D.N x.pullback.N 1)]
    (ρ : Measure x.domain) (ν : Measure (WeylQuotient A.D.N x.pullback.N 1))
    (U : Set ℂ) (m mA κ : ℂ → ℂ)
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act) : Prop :=
  A.ClearedValues (A.translate x) R ∧
  (∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))),
    x.Realizes (A.family s) ρ J ∧ ∀ f, R s f = m s • J f) ∧
  (∃ B, Entry A x ν U mA κ B) ∧
  ∀ B, Entry A x ν U mA κ B → ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    R s = x.normalizedOperator (A.family s) (B s) (κ s)

end Langlands.Endoscopy.CoTempered.MainDiagram.LiteralInverse

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MeasureTheory ReflectionAdjoint MaximalReflection LiteralInverse
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r v t

set_option maxHeartbeats 1600000 in
/-- Weyl and same-Levi continuations on the forward and reflected half-planes. -/
def ReflectionChambersStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
    (C : ArthurBlock F) (I : InversionFields ψ)
    (x : Lift A.D A.D) [MeasurableSpace x.domain] [BorelSpace x.domain]
    [MeasurableSpace (WeylQuotient A.D.N x.pullback.N 1)]
    [BorelSpace (WeylQuotient A.D.N x.pullback.N 1)]
    (ρ : Measure x.domain) (ν : Measure (WeylQuotient A.D.N x.pullback.N 1)) (a : A.D.M → ℝ),
    IsClosed (A.D.M : Set G) → IsLine A.family a →
    MeasurePreserving x.transports_pullback.quotient ν ρ → ReflectionMeasure A.D x ν →
    (PointPresentation.{g,r,v,t} A x ν →
      ∃ c : ℝ, ∃ R, Chamber A x ρ ν {s | c < s.re} (C.multiplier μ I)
        (arthurSameLevi μ C.X C.Y C.T) (C.left μ I) R) ∧
    (PointPresentation.{g,r,v,t} (flipLine A) x ν →
      ∀ ζ : ℂˣ, ∃ c : ℝ, ∃ R, Chamber A x ρ ν {s | c < (-s).re}
        (fun s => (ζ : ℂ) * C.multiplier μ I (-s))
        (fun s => arthurSameLevi μ C.X C.Y C.T (-s))
        (fun s => (ζ : ℂ) * C.left μ I (-s)) R)

end Langlands.Endoscopy.CoTempered.MainDiagram

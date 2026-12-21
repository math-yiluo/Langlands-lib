import Langlands.Endoscopy.CoTempered.ArthurAdjoint
import Langlands.Endoscopy.CoTempered.WeylAdjoint
import Langlands.Endoscopy.CoTempered.RadicalMeasure
import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory ReflectionAdjoint HarmonicAnalysis
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open scoped ComplexConjugate

universe u g v

namespace LiteralInverse
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)

abbrev back : Lift D D where
  rep := w.rep⁻¹
  carries x := by
    simpa [mul_assoc] using (w.carries (w.rep⁻¹ * x * w.rep)).symm

def unitLift (D : Parabolic G) : Lift D D where
  rep := 1
  carries x := by simp

def forthBack : LiftProduct w (back w) (unitLift D) where
  z := 1
  central := (Subgroup.center D.M).one_mem
  rep := by simp [unitLift]

def backForth : LiftProduct (back w) w (unitLift D) where
  z := 1
  central := (Subgroup.center D.M).one_mem
  rep := by simp [unitLift]

section
variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient D.N w.pullback.N 1)]

def sameMeasure (ρ : Measure w.domain) : Measure (WeylQuotient D.N w.pullback.N 1) :=
  ρ.map w.transports_pullback.quotient.symm

end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)

def leftUnit (B : ArthurBlock F) (I : InversionFields ψ) : ℂˣ :=
  (weylLambda μ I)⁻¹ * halfValue μ B.X B.Y B.T 0

def reverseCorrection (B C : ArthurBlock F) (I I' : InversionFields ψ) : ℂˣ :=
  (leftUnit μ C I' * leftUnit μ B I)⁻¹

end

section
variable {P M N : Subgroup G} {O : OuterParabolic P M N} (R : Reflection O)
  [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace (WeylQuotient N N R.w⁻¹)] [BorelSpace (WeylQuotient N N R.w⁻¹)]

def backMeasure (dn : Measure N) : Measure (back R.onOuter).domain :=
  dn.map (fun n : N => (Quotient.mk _ n : reverseDomain R.onOuter))

end
end LiteralInverse

open LiteralInverse

/-- Measures and left translations for the literal inverse Weyl representative. -/
def LiteralInverseStatement : Prop :=
  (∀ {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N w.pullback.N 1)] (ρ : Measure w.domain),
    MeasurePreserving w.transports_pullback.quotient (sameMeasure w ρ) ρ) ∧
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N : Subgroup G} {O : OuterParabolic P M N} (R : Reflection O)
    [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace (WeylQuotient N N R.w⁻¹)] [BorelSpace (WeylQuotient N N R.w⁻¹)]
    [MeasurableSpace M] [MeasurableSpace R.maximalDomain]
    [BorelSpace R.maximalDomain] [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    {F : Type u} [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (dx : AdditiveHaarMeasure F) {d e : ℕ} (C : RadicalChart F N d e)
    (K : OpenSubgroup G) (_hk : IsCompact (K : Set G))
    (_hi : ∀ x : G, ∃ (p : P) (k : K), x = p.val * k.val) (_hp : IsClosed (P : Set G))
    (dm : Measure M) (_hr : dm.IsMulRightInvariant)
    (_hm : MeasurePreserving R.onOuter.levi dm dm)
    (_hδ : ∀ m : M, conj ((Reflection.outer O).half.toMonoidHom
          (Subgroup.inclusion O.split.levi_le m) : ℂ) *
        ((Reflection.outer O).half.toMonoidHom
          (Subgroup.inclusion O.split.levi_le (R.onOuter.levi m)) : ℂ) = 1),
    (C.volume dx).IsHaarMeasure ∧ (C.volume dx).IsMulRightInvariant ∧
    Geometry K.toSubgroup R.onOuter dm (C.volume dx)
      (R.maximalMeasure (C.volume dx)) (backMeasure R (C.volume dx))) ∧
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)}
    (μ : SelfDualMeasure F (baseExtension F) ψ)
    (B C : ArthurBlock F) (I I' : InversionFields ψ) (ζ : ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V) (_h : B.Opposite μ C)
    (_h₀ : (ζ : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1) (s : ℂ),
    let a := B.left μ I s
    let b := (ζ : ℂ) * C.left μ I' (-s)
    (forthBack w).LeftCocycle (forthBack w).transports_pullback
      (back w).transports_pullback (unitLift D).transports_pullback π a b 1 ∧
    (backForth w).LeftCocycle (backForth w).transports_pullback
      w.transports_pullback (unitLift D).transports_pullback (w.act π) b a 1) ∧
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)}
    (μ : SelfDualMeasure F (baseExtension F) ψ)
    (U : Set ℂ)
    (blocks : LeviParabolic D.M → LeviParabolic D.M → ArthurBlock F)
    (fields : G → InversionFields ψ),
    let B := blocks D.toLevi w.pullback
    let C := blocks w.pullback D.toLevi
    let I := fields w.rep
    let I' := fields w.rep⁻¹
    let ζ := reverseCorrection μ B C I I'
    B.Opposite μ C → ‖B.left μ I 0‖ = 1 →
    AdjointScalars.{u,g} w (fun s => (B.multiplier μ I s)⁻¹)
      (fun t => ((ζ : ℂ) * C.multiplier μ I' (-t))⁻¹) (fun _ => 1) U)

end Langlands.Endoscopy.CoTempered.MainDiagram

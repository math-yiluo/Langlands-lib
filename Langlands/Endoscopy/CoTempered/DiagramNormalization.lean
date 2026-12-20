import Langlands.Endoscopy.CoTempered.DiagramGamma
import Langlands.Endoscopy.GenericIntertwining.RestrictionGamma
import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.LocalFactor.DeligneHenniartStatement

/-! # The two graded normalizers in the classical intertwining diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology Parameter Parameter.LocalKind Langlands.Endoscopy.Classification GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe u g
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}

/-- A field for a reduced root, with the self-dual measure for the trace character. -/
structure RootField (ψ : AdditiveCharacter F (baseExtension F)) where
  K : Extension F
  measure : SelfDualMeasure F K (traceCharacter F (baseExtension F) K bot_le ψ)

/-- Field data indexed with multiplicity by the two kinds of inverted positive roots.
Each entry of the second list is ordered as the smaller field, then its quadratic extension. -/
structure InversionFields (ψ : AdditiveCharacter F (baseExtension F)) where
  sl : List (RootField ψ)
  su : List (RootField ψ × RootField ψ)
  quadratic : ∀ x ∈ su, x.1.K.field ≤ x.2.K.field ∧
    Module.finrank F.Carrier x.2.K.field = 2 * Module.finrank F.Carrier x.1.K.field

variable (μ : SelfDualMeasure F (baseExtension F) ψ)
  (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ))

/-- The Langlands induction constant on the common closure. -/
def fieldLambda : ℂˣ :=
  let z := normalizedSystem.{u,u} F
  extensionLambda F z.val.1 z.val.2 z.property (baseExtension F) E bot_le ψ μ ν

/-- The two root products of §1.7. -/
def weylLambda (I : InversionFields ψ) : ℂˣ :=
  (I.sl.map fun x => fieldLambda μ x.measure).prod *
  (I.su.map fun x => fieldLambda μ x.2.measure ^ 2 * (fieldLambda μ x.1.measure)⁻¹).prod

variable (A : ARep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (R : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)

/-- Grade one before restriction of scalars, including monodromy. -/
def mixedPair : GradedPair.{u,u} F E where
  weight := 1
  positive := Nat.zero_lt_one
  pair := artinFactorPair F E (tensorL (associatedArtinRep A) (dualL Y))
  cont := artinFactorPair_continuous F E _

/-- The modified gamma factor of the induced grade over the base field. -/
def inducedMixed (s : ℂ) : ℂ :=
  let z := normalizedSystem.{u,u} F
  let a := GradedPair.induced F (baseExtension F) E bot_le (mixedPair A Y)
  modifiedGamma F (baseExtension F) z.val.1 z.val.2 z.property ψ μ.val a.pair a.cont
    (parameterFrobenius F (baseExtension F)) (a.weight * s)

/-- Multiplier of the raw operator for the two-grade model. Here `R` is the
pure grade, and the base-field induced pair is the mixed grade. -/
def gradedMultiplier (I : InversionFields ψ) (s : ℂ) : ℂ :=
  ((weylLambda μ I : ℂ) * (inducedMixed μ A Y s *
    normalizedGamma.{u,u} F (baseExtension F) R ψ μ.val (2 * s))⁻¹)⁻¹

/-- The factor left after extracting the mixed gamma over the extension field. -/
def commonMultiplier (I : InversionFields ψ) (k : ℕ) (s : ℂ) : ℂ :=
  (weylLambda μ I : ℂ)⁻¹ * (fieldLambda μ ν : ℂ) ^ k *
    normalizedGamma.{u,u} F (baseExtension F) R ψ μ.val (2 * s)

/-- Comparison for two lifts with the same representative. The two residual
parameters may be arbitrary of the same degree. -/
def DiagramNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
    (ν : SelfDualMeasure F E (traceCharacter F (baseExtension F) E bot_le ψ))
    {m n d : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) m)
    (Y Z : LRep nonarchimedean (weilSubgroup F E) n)
    (R : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
    {G M M₀ : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [Group M₀] [TopologicalSpace M₀]
    {P : ParabolicModel G M} {P₀ : ParabolicModel G M₀} (w : P.Lift) (w₀ : P₀.Lift)
    (I : G → InversionFields ψ), w.rep = w₀.rep →
    let a := gradedMultiplier μ A Y R (I w.rep)
    let b := gradedMultiplier μ A Z R (I w₀.rep)
    let common := commonMultiplier μ ν R (I w.rep) (m * n)
    let ψE := traceCharacter F (baseExtension F) E bot_le ψ
    let num := mixedFactor A Y ψE ν.val
    let den := mixedFactor A Z ψE ν.val
    (∀ s, a s = common s * num s ∧ b s = common s * den s) ∧
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), a s = common s * num s ∧ b s = common s * den s ∧
      common s ≠ 0 ∧ num s ≠ 0 ∧ den s ≠ 0)


end Langlands.Endoscopy.CoTempered.MainDiagram

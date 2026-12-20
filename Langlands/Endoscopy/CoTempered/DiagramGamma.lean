import Langlands.Endoscopy.Parameter.TensorParity
import Langlands.Endoscopy.Parameter.LClassOperations
import Langlands.Endoscopy.Parameter.GammaProduct

/-! # The conjugation and quotient in the classical intertwining diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.Endoscopy.LocalFactor

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : Option (QuadraticWeilLift F E)) {m n : ℕ}

/-- The identity in the ordinary case, or the action of the chosen lift. -/
def weilAction : ConjugationData (weilSubgroup F E) :=
  match s with
  | none => ConjugationData.untwisted _
  | some t => t.weilData

/-- Conjugate just the GL block before forming its associated L-parameter. -/
def conjugateBlock (A : ARep nonarchimedean (weilSubgroup F E) m) :
    ARep nonarchimedean (weilSubgroup F E) m :=
  match s with
  | none => A
  | some t => t.conjugateA A

/-- The mixed factor in the operator normalization, with the dual on the
residual parameter. The twist variable is the argument of the gamma function. -/
def mixedFactor (A : ARep nonarchimedean (weilSubgroup F E) m)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) : ℂ → ℂ :=
  normalizedGamma.{u,u} F E (tensorL (associatedArtinRep A) (dualL Y)) ψ μ

/-- Compare the two mixed factors with the quotient in Theorem 6.5.1.
The infinitesimal-parameter intertwiner is between the residual parameters. -/
def DiagramGammaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (s : Option (QuadraticWeilLift F E)) {m n : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) m)
    (B : ARep nonarchimedean (weilSubgroup F E) n)
    (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    let D := (weilAction s).prodTrivial SL₂
    IsConjugateSelfDual (D.prodTrivial SL₂) A.val →
    IsConjugateSelfDual (D.prodTrivial SL₂) B.val →
    IsConjugateSelfDual D φ.val →
    ∀ g : ComplexGL n,
    (∀ w, g * artinLambda F E (associatedArtinRep B) w = artinLambda F E φ w * g) →
    let num := mixedFactor A (associatedArtinRep B) ψ μ
    let den := mixedFactor A φ ψ μ
    let X := associatedArtinRep (conjugateBlock s A)
    let U := tensorL X (associatedArtinRep B)
    let V := tensorL X φ
    let ratio := fun z => normalizedGamma.{u,u} F E U ψ μ z / normalizedGamma.{u,u} F E V ψ μ z
    (fun z => num z / den z) = ratio ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), num z ≠ 0 ∧ den z ≠ 0) ∧
    ExtendsAtZero ratio ((-1 : ℂ) ^ (artinOrder.{u,u} F E U - artinOrder.{u,u} F E V))

end Langlands.Endoscopy.CoTempered.MainDiagram

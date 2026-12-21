import Langlands.Endoscopy.Classical.ReflectionFactors

/-! # The two Arthur multipliers of a graded reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.ClassicalReflection

universe u

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)
  (X : ARep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
  (I : InversionFields ψ)

/-- Modified gamma for the induced mixed grade and the pure grade together. -/
abbrev twoGrades (s : ℂ) : ℂ :=
  inducedMixed μ X Y s * normalizedGamma.{u,u} F (baseExtension F) T ψ μ.val (2 * s)

/-- The full Weil–Deligne epsilon at one half after twisting each grade. -/
def halfValue (s : ℂ) : ℂˣ :=
  (Tower.epsilon μ (GradedPair.induced F (baseExtension F) E bot_le
    (mixedPair X Y))).val (1 / 2 + s) * (Tower.epsilon μ (Tower.second T)).val (1 / 2 + 2 * s)

/-- The scalar multiplying left translation by the chosen lift. -/
def arthurLeft (s : ℂ) : ℂ :=
  (weylLambda μ I : ℂ)⁻¹ * (halfValue μ X Y T s : ℂ)

/-- The multiplier of the raw integral between parabolics with the same Levi. -/
def arthurSameLevi (s : ℂ) : ℂ :=
  twoGrades μ X Y T s / (halfValue μ X Y T s : ℂ)

end

/-- Factorization and common entire denominator for the reflection multipliers. -/
def ArthurMultipliersStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}
    (μ : SelfDualMeasure F (baseExtension F) ψ)
    (X : ARep nonarchimedean (weilSubgroup F E) m)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
    (I : InversionFields ψ),
    let r := gradedMultiplier μ X Y T I
    let a := arthurSameLevi μ X Y T
    let k := arthurLeft μ X Y T I
    (∀ s, r s = k s * a s) ∧
    AnalyticOnNhd ℂ k Set.univ ∧ (∀ s, k s ≠ 0) ∧
    ∃ D P Q : ℂ → ℂ, AnalyticOnNhd ℂ D Set.univ ∧ AnalyticOnNhd ℂ P Set.univ ∧
      AnalyticOnNhd ℂ Q Set.univ ∧ (∃ t, D t ≠ 0 ∧ P t ≠ 0 ∧ Q t ≠ 0) ∧
      ∀ s, r s = P s / D s ∧ a s = Q s / D s

end Langlands.Endoscopy.CoTempered.MainDiagram

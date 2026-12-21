import Langlands.Endoscopy.CoTempered.ArthurMultipliers
import Langlands.Endoscopy.GenericIntertwining.SameLevi

/-! # Conjugation of the two-grade Arthur normalizing factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart ClassicalReflection MainDiagram
open scoped ComplexConjugate

universe u g

section Factors
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}

/-- Matrix comparison of the two geometric Frobenius operators on
inertia-fixed monodromy kernels. -/
def ConjugateMatrices {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : Module.End ℂ V) (g : Module.End ℂ W) : Prop :=
  ∃ (n : ℕ) (v : Module.Basis (Fin n) ℂ V) (w : Module.Basis (Fin n) ℂ W),
    LinearMap.toMatrix w w g = (LinearMap.toMatrix v v f).map conj

abbrev BaseGrade (F : PadicField.{u} p) := GradedPair.{u,u} F (baseExtension F)

variable (μ : SelfDualMeasure F (baseExtension F) ψ)

def gradeL (a : BaseGrade F) : ℂ → ℂ :=
  pairL F (baseExtension F) a.pair (parameterFrobenius F (baseExtension F))

def gradeEpsilon (a : BaseGrade F) (z : ℂ) : ℂ := (Tower.epsilon μ a).val z

/-- The epsilon monomial centered at the half, with the full WD correction. -/
def HasSlope (a : BaseGrade F) (c : ℝ) : Prop :=
  ∀ z : ℂ, gradeEpsilon μ a (1 / 2 + z) = gradeEpsilon μ a (1 / 2) * Complex.exp (c * z)

/-- Grades are compared before twisting. The conductor slope is common, while
no relation on the two epsilon root numbers is required here. -/
structure OppositeGrade (a b : BaseGrade F) : Prop where
  frobenius : ConjugateMatrices
    (WeilDeligne.kernelOperator a.pair (inertia F (baseExtension F))
      (parameterFrobenius F (baseExtension F)).val)
    (WeilDeligne.kernelOperator b.pair (inertia F (baseExtension F))
      (parameterFrobenius F (baseExtension F)).val)
  slope : ∃ c : ℝ, HasSlope μ a c ∧ HasSlope μ b c

/-- Arthur (2.3.3), with δ the quotient of the shifted epsilon values. -/
def gradeFactor (a : BaseGrade F) (z : ℂ) : ℂ :=
  gradeL a z / (gradeEpsilon μ a z / gradeEpsilon μ a (1 / 2 + z)) / gradeL a (1 + z)

/-- Parameters of the mixed and pure grades for one ordering of the parabolics. -/
structure ArthurBlock (F : PadicField.{u} p) where
  E : Extension F
  m : ℕ
  n : ℕ
  d : ℕ
  X : ARep nonarchimedean (weilSubgroup F E) m
  Y : LRep nonarchimedean (weilSubgroup F E) n
  T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d

namespace ArthurBlock
variable (B : ArthurBlock F)

def mixed : BaseGrade F := GradedPair.induced F (baseExtension F) B.E bot_le (mixedPair B.X B.Y)

def pureGrade : BaseGrade F := Tower.second B.T

def factor (s : ℂ) : ℂ := gradeFactor μ B.mixed s * gradeFactor μ B.pureGrade (2 * s)

def oppositeFactor (t : ℂ) : ℂ := B.factor μ (-t)

def left (I : InversionFields ψ) : ℂ → ℂ := arthurLeft μ B.X B.Y B.T I

def multiplier (I : InversionFields ψ) : ℂ → ℂ := gradedMultiplier μ B.X B.Y B.T I

def Opposite (C : ArthurBlock F) : Prop :=
  OppositeGrade μ B.mixed C.mixed ∧ OppositeGrade μ B.pureGrade C.pureGrade

end ArthurBlock
end Factors

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G}

/-- The actual normalizers agree on the chamber with the §1.7 multipliers.
The scalar `ζ` converts the reverse formula to the literal inverse representative.
The two conditions at zero concern only the left translations of §A.6. -/
def AdjointScalars (w : Lift D D) (r r' e : ℂ → ℂ) (A : Set ℂ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F)) (μ : SelfDualMeasure F (baseExtension F) ψ)
    (blocks : LeviParabolic D.M → LeviParabolic D.M → ArthurBlock F)
    (fields : G → InversionFields ψ) (ζ : ℂˣ),
    let B := blocks D.toLevi w.pullback
    let C := blocks w.pullback D.toLevi
    let I := fields w.rep
    let I' := fields w.rep⁻¹
    B.Opposite μ C ∧
    ‖B.left μ I 0‖ = 1 ∧
    (ζ : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1 ∧
    (∀ s ∈ A, e s * (r s)⁻¹ = B.multiplier μ I s) ∧
    (∀ t ∈ (fun s : ℂ => -conj s) '' A, (r' t)⁻¹ = (ζ : ℂ) * C.multiplier μ I' (-t))

/-- The same-Levi conjugation law and its transfer to the two Weyl normalizers. -/
def ArthurAdjointStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D) (r r' e : ℂ → ℂ) (A : Set ℂ),
    (∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {ψ : AdditiveCharacter F (baseExtension F)}
      (μ : SelfDualMeasure F (baseExtension F) ψ) (B C : ArthurBlock F)
      (I : InversionFields ψ), B.Opposite μ C → ∀ s : ℂ,
        conj (B.factor μ s) = C.oppositeFactor μ (-conj s) ∧
        (B.factor μ s)⁻¹ = arthurSameLevi μ B.X B.Y B.T s ∧
        B.multiplier μ I s = B.left μ I s * (B.factor μ s)⁻¹) ∧
    (AdjointScalars.{u,g} w r r' e A →
      ∀ s ∈ A, conj (e s * (r s)⁻¹) = (r' (-conj s))⁻¹)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint

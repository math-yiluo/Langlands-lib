import Langlands.Endoscopy.CoTempered.ArthurAdjoint

/-!
# Spectral duality and unit root numbers of the two grades of a maximal reflection

The opposite ordering of a maximal reflection has the Killing-dual grades, and the
grades of an Arthur-type parameter are conjugate to their duals. These two
Weil–Deligne relations give the common conductor slope, the conjugate geometric
Frobenius matrices, and, under the complex-conjugation law for Deligne's local
constants, the unit modulus of the centered forward Arthur factor.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem NonabelianSystem.DeligneHenniart ClassicalReflection MainDiagram
open VirtualRepresentation
open scoped ComplexConjugate

universe u

section Grades
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

/-- A complex-antilinear bijection of Weil–Deligne pairs that commutes with the
Weil action and with monodromy: the target is isomorphic to the complex conjugate
of the source. -/
structure AntilinearPairEquiv {E : Extension F} (A B : Pair.{u,u} F E) where
  toEquiv : A ≃ₛₗ[starRingEnd ℂ] B
  weil : ∀ (w : weilSubgroup F E) (x : A),
    toEquiv (A.representation w x) = B.representation w (toEquiv x)
  monodromy : ∀ x : A, toEquiv (A.monodromy x) = B.monodromy (toEquiv x)

/-- The relation between a grade `a` of the forward radical and the corresponding
grade `b` of the opposite ordering: `b` is the contragredient of `a`, with negative
transpose monodromy, and `b` is the complex conjugate of `a`. -/
structure GradeReflection (a b : BaseGrade F) : Prop where
  dual : Nonempty (WeilDeligneRepresentation.Equiv b.pair a.pair.dual)
  conjugate : Nonempty (AntilinearPairEquiv a.pair b.pair)

/-- Both grades of the two orderings correspond under `GradeReflection`. -/
def ReflectionGrades (B C : ArthurBlock F) : Prop :=
  GradeReflection B.mixed C.mixed ∧ GradeReflection B.pureGrade C.pureGrade

end Grades

/-- Complex conjugation of Deligne's local constants (Tate, *Number theoretic
background*, (3.6.10)–(3.6.11) together with (3.4.3)): if a continuous representation `B` of
the Weil group of `E` is the complex conjugate of `A`, then for every Haar measure
`μ` and spectral variable `s`,
`conj ε(A ⊗ ω_s, ψ, μ) = ε(B ⊗ ω_{conj s}, ψ⁻¹, μ)`. -/
def EpsilonConjugationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,u} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    (A B : FiniteRepresentation.{0, u, u} ℂ (weilSubgroup F E))
    (hA : A.IsContinuous) (hB : B.IsContinuous) (f : A ≃ₛₗ[starRingEnd ℂ] B),
    (∀ (w : weilSubgroup F E) (x : A), f (A.representation w x) = B.representation w (f x)) →
    ∀ s : ℂ,
      conj (conditionalDeligneValue F e ε hε E ψ μ
          (ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E) ⟨A, hA⟩) s : ℂ) =
        (conditionalDeligneValue F e ε hε E (oppositeCharacter F E ψ) μ
          (ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E) ⟨B, hB⟩)
          (conj s) : ℂ)

/-- Local-parameter input for the maximal reflection: from the Weil–Deligne
relations of the grades, the two orderings are opposite, and under the
conjugation law the centered forward Arthur factor has modulus one. -/
def ArthurSpectralDualityStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F)) (μ : SelfDualMeasure F (baseExtension F) ψ)
    (B C : ArthurBlock F) (I : InversionFields ψ),
    ReflectionGrades B C →
      B.Opposite μ C ∧ (EpsilonConjugationStatement.{u} → ‖B.left μ I 0‖ = 1)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint

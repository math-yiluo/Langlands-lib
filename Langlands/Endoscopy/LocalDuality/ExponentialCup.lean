import Langlands.Endoscopy.LocalDuality.FiniteTensor
import Langlands.ClassFieldTheory.Local.Cohomology
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exponential boundary and evaluation of the finite Tate pairing -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory Tate groupCohomology ClassFieldTheory.Local
open scoped MonoidalCategory

universe u

/-- The exponential with kernel the ordinary integers. -/
def periodExp (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)

/-- Evaluation of the exponential on a class of rationals modulo the integers. -/
def HasPhase (r : RationalModIntegers) (z : ℂˣ) : Prop :=
  ∀ q : ℚ, rationalClass q = r → periodExp (q : ℂ) = (z : ℂ)

variable {G : Type u} [Group G] (A D : Rep.{u} IntegralScalar.{u} G)

/-- The connecting cocycle of a fixed character, with the dual action on the left. -/
def IsExponentialBoundary (κ : fixedDual (integralAction D))
    (b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) : Prop :=
  IsDualCocycle D b ∧ ∃ L : D →+ ℂ,
    (∀ x : D, periodExp (L x) = (κ.val (Multiplicative.ofAdd x) : ℂ)) ∧
    ∀ (g : G) (x : D), ((b g x).down : ℂ) = L (D.ρ g⁻¹ x) - L x

/-- The evaluated cup represents a specified character value. -/
def HasCupValue (inv : H2 A →+ RationalModIntegers)
    (b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (z : cocycles₁ (A ⊗ D)) (v : ℂˣ) : Prop :=
  ∃ c : cocycles₂ A, c.val = evaluationCup A D b z.val ∧ HasPhase (inv (H2π A c)) v

/-- For the positive reciprocal normalization, the exponential of the invariant
of the evaluation cup is the restriction of the character to torsion coinvariants. -/
def ExponentialCupStatement : Prop :=
  NormZeroCocycleStatement.{u} →
  ∀ (G : Type u) [Group G] [Fintype G] (A D : Rep.{u} IntegralScalar.{u} G)
    [Module.Free IntegralScalar.{u} D] [Module.Finite IntegralScalar.{u} D]
    (κ : fixedDual (integralAction D)),
    (∃ b, IsExponentialBoundary D κ b) ∧
    ∀ (inv : H2 A →+ RationalModIntegers) (a : cocycles₂ A),
      inv (H2π A a) = rationalClass (1 / (Fintype.card G : ℚ)) →
      ∀ (e : TorsionCoinvariants (integralAction D) ≃+ H1 (A ⊗ D)),
        IsTensorClassMap A D a e → ∀ b, IsExponentialBoundary D κ b →
        ∀ (ξ : TorsionCoinvariants (integralAction D)) (z : cocycles₁ (A ⊗ D)),
          H1π _ z = e ξ → HasCupValue A D inv b z
            (torsionRestriction (integralAction D) κ (Multiplicative.ofAdd ξ))

end Langlands.Endoscopy.LocalDuality

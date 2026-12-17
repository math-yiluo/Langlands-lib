import Langlands.Endoscopy.Truncation.SplitCentre
import Langlands.TraceFormula.TwistedOrbital

/-! # The geometric kernel for tests compactly supported modulo the split centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme Global AdelicGroupPoints ArthurTruncation TraceFormula

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G

/-- Test with inverse central character and compact support modulo the split centre. -/
structure KernelTest (χ : Z →* Circle) (f : A → ℂ) : Prop where
  continuous : Continuous f
  character : ∀ (z : Z) (x : A), f (z.val * x) = (↑(χ z)⁻¹ : ℂ) * f x
  support : ∃ C : Set A, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ z : Z, ∃ c ∈ C, g = z.val * c

/-- The ordinary automorphic kernel with its second variable fixed. -/
def column (f : A → ℂ) (y x : A) : ℂ := twistedKernel Γ (MonoidHom.id A) f x y

/-- Finiteness uniform on compact sets in the two adelic variables. -/
def FiniteKernel (θ : A ≃ₜ* A) (f : A → ℂ) : Prop :=
  ∀ C D : Set A, IsCompact C → IsCompact D →
    {δ : Γ | ∃ x ∈ C, ∃ y ∈ D, f (x⁻¹ * δ.val * θ y) ≠ 0}.Finite

/-- The rational sum defining the column and the corresponding twisted sum are
locally finite. The two variables have mutually inverse central characters. -/
def KernelFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (χ : RestrictionSplitCentre.canonicalSubgroup F G →* Circle)
      (f : AdelicGroupPoints F G → ℂ), KernelTest χ f →
      FiniteKernel (ContinuousMulEquiv.refl _) f ∧
      Continuous (Function.uncurry (column f)) ∧
      (∀ y, IsLocallyBoundedInvariant (rationalSubgroup F G) (column f y) ∧ IsSection χ (column f y)) ∧
      (∀ x, IsSection χ⁻¹ (fun y => column f y x)) ∧
      ∀ b : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G,
        (∀ x, b x ∈ rationalSubgroup F G ↔ x ∈ rationalSubgroup F G) →
        FiniteKernel b.symm (f ∘ b) ∧ ∀ x y,
          twistedKernel (rationalSubgroup F G) b.symm (f ∘ b) x y = column f y (b x)

end Langlands.Endoscopy.Truncation

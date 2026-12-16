import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Rep.Basic

/-! # A tensor cocycle from a norm-zero element and its evaluation pairing -/

noncomputable section

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

universe u

namespace Langlands.Tate

variable {R G : Type u} [CommRing R] [Group G] (A D : Rep.{u} R G)

/-- The crossed homomorphism equation with the contragredient action on `Dᵛ`. -/
def IsDualCocycle (b : G → D →ₗ[R] R) : Prop :=
  ∀ (g h : G) (x : D), b (g * h) x = b g x + b h (D.ρ g⁻¹ x)

/-- Contract the second tensor factor with a linear form. -/
def contractRight (f : D →ₗ[R] R) : (A ⊗[R] D) →ₗ[R] A :=
  TensorProduct.lift ((LinearMap.lsmul R A).flip.compl₂ f)

/-- Inhomogeneous evaluation cup, with the dual cocycle on the left. -/
def evaluationCup (b : G → D →ₗ[R] R) (z : G → A ⊗[R] D) (p : G × G) : A :=
  contractRight A D (b p.1) ((A ⊗ D).ρ p.1 (z p.2))

variable [Fintype G]

/-- Tensor cochain normalized for evaluation by the exponential boundary. -/
def normZeroCochain (a : cocycles₂ A) (x : D) (g : G) : A ⊗[R] D :=
  ∑ t : G, a (g, t) ⊗ₜ[R] D.ρ (g * t) x

/-- Scalar obtained by pairing the negative sum of the dual cocycle with `x`. -/
def dualSum (b : G → D →ₗ[R] R) (x : D) : R := -∑ g : G, b g x

/-- The norm-zero cochain is a cocycle. Its cup with any dual cocycle represents
the multiple of the original class given by `dualSum`. -/
def NormZeroCocycleStatement : Prop :=
  ∀ {R G : Type u} [CommRing R] [Group G] [Fintype G] (A D : Rep.{u} R G)
    (a : cocycles₂ A) (x : D), (∑ g : G, D.ρ g x) = 0 →
    normZeroCochain A D a x ∈ cocycles₁ (A ⊗ D) ∧
    ∀ b : G → D →ₗ[R] R, IsDualCocycle D b →
      ∃ c : cocycles₂ A, c.val = evaluationCup A D b (normZeroCochain A D a x) ∧
        H2π A c = dualSum D b x • H2π A a

end Langlands.Tate

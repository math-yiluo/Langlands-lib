import Langlands.Endoscopy.Weighted.LocalDeformation

/-! # Removing torus denominators from norms in a polynomial chart -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
open LogGerm

universe t

variable {I ι κ J : Type} [Fintype I] {F : Type t} [Field F]

/-- Polynomials in the integration variables with Laurent coefficients.
Only the degree in the integration variables is bounded. -/
def space (F : Type t) [Field F] (I ι : Type) [Fintype I] (D : ℕ) :
    Submodule F (Torus F I → (ι → F) → F) :=
  Submodule.span F {f | ∃ (α : I → ℤ) (p : MvPolynomial ι F), p.totalDegree ≤ D ∧
    f = fun b x => (eval α b : F) * MvPolynomial.eval x p}

def Primitive (α : I → ℤ) : Prop := ∃ ν : I → ℤ, ∑ i, α i * ν i = 1

def wall (α : I → ℤ) (b : Torus F I) : F := (eval α b : F) - 1

def walls [Fintype J] (α : J → I → ℤ) (b : Torus F I) : F := ∏ j, wall (α j) b

/-- Polynomial representatives in the independent parameter and inverse
coordinates used in `LogChart`. -/
def Represents (D : ℕ) (p : MvPolynomial ((I ⊕ I) ⊕ ι) F) (f : Torus F I → (ι → F) → F) : Prop :=
  (∀ z : I ⊕ I → F, (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) p).totalDegree ≤ D) ∧
  ∀ b x, MvPolynomial.eval (Sum.elim (splitParameters b) x) p = f b x

def RepresentationStatement : Prop :=
  ∀ (F : Type t) [Field F] (I ι : Type) [Fintype I] [Fintype ι] (D : ℕ),
    ∀ f ∈ space F I ι D, ∃ p, Represents D p f

/-- The open set belongs to the integration variables. The neighborhood
in the torus is allowed to depend on the integration point. -/
def DivisionStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] (I ι : Type) [Fintype I] [Fintype ι]
    (D : ℕ) (α : I → ℤ), Primitive α → ∀ (U : Set (ι → F)), IsOpen U → U.Nonempty →
    ∀ f ∈ space F I ι D, (∀ x ∈ U, ∀ᶠ b in 𝓝 (1 : Torus F I), eval α b = 1 → f b x = 0) →
      ∃ g ∈ space F I ι D, ∀ b x, f b x = wall α b * g b x

/-- A vector norm with the indicated denominator is polynomial in norm
near one if it stays bounded on a nonempty open set of integration points.
A single lower bound provides a nonvanishing coordinate at one. -/
def NormStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] [IsUltrametricDist F]
    (I ι κ J : Type) [Fintype I] [Fintype ι] [Fintype κ] [Fintype J]
    (D : ℕ) (α : J → I → ℤ), (∀ j, Primitive (α j)) →
    ∀ (T : Set (Torus F I)), Dense T → (∀ b ∈ T, walls α b ≠ 0) →
    ∀ (u : Torus F I → F), ContinuousAt u 1 → u 1 ≠ 0 →
    ∀ (f : κ → Torus F I → (ι → F) → F), (∀ k, f k ∈ space F I ι D) →
    ∀ (W : Torus F I → (ι → F) → ℝ),
    (∀ᶠ b in 𝓝[T] 1, ∀ x, ‖fun k => f k b x‖ = ‖u b * walls α b‖ * W b x) →
    ∀ (U : Set (ι → F)), IsOpen U →
    (∀ x ∈ U, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, W b x ≤ B) →
    ∀ x₀ ∈ U, (∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝[T] 1, c ≤ W b x₀) →
    ∃ g : κ → Torus F I → (ι → F) → F, (∀ k, g k ∈ space F I ι D) ∧
      (∀ᶠ b in 𝓝[T] 1, ∀ x, W b x = ‖fun k => g k b x‖) ∧ ∃ k, g k 1 x₀ ≠ 0

def TorusCancellationStatement : Prop :=
  RepresentationStatement.{t} ∧ DivisionStatement.{t} ∧ NormStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified.TorusCancellation

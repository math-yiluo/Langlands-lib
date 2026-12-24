import Langlands.Endoscopy.Weighted.RootOrders

/-! # Simultaneous specialization of two normalized orbit vectors -/

noncomputable section
open Classical Filter Topology
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t

/-- Clearing primitive walls and a factor continuous and nonzero at one
makes each coordinate Laurent polynomial in the torus and polynomial in
the orbit coordinates. -/
def WallNumerator {F : Type t} [NontriviallyNormedField F]
    {I ι κ : Type} [Fintype I] (D : ℕ) (T : Set (Torus F I)) (u : Torus F I → F)
    (w : Torus F I → (ι → F) → κ → F) : Prop :=
  ContinuousAt u 1 ∧ u 1 ≠ 0 ∧
  ∃ (N : ℕ) (β : Fin N → I → ℤ) (f : κ → Torus F I → (ι → F) → F),
    (∀ i, Primitive (β i)) ∧ (∀ b ∈ T, walls β b ≠ 0) ∧ (∀ k, f k ∈ space F I ι D) ∧
    ∀ᶠ b in 𝓝[T] 1, ∀ x k, f k b x = u b * walls β b * w b x k

/-- Pointwise upper bounds on an open set, and a positive lower bound
at one point of that set. -/
def OrbitBounds {F : Type t} [NontriviallyNormedField F]
    {I ι κ : Type} [Fintype κ] (T : Set (Torus F I))
    (w : Torus F I → (ι → F) → κ → F) : Prop :=
  ∃ U : Set (ι → F), IsOpen U ∧
    (∀ x ∈ U, ∃ M : ℝ, ∀ᶠ b in 𝓝[T] 1, ‖w b x‖ ≤ M) ∧
    ∃ x ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝[T] 1, c ≤ ‖w b x‖

/-- Cancel walls in the vector itself, then find a common orbit point for
two different symmetric normalizations with separate bounds. -/
def OrbitSpecializationStatement : Prop :=
  ∀ {F : Type t} [NontriviallyNormedField F] [IsUltrametricDist F]
    {I ι κ : Type} [Fintype I] [Fintype ι] [Fintype κ] (D : ℕ)
    (T : Set (Torus F I)) (u : Torus F I → F) (w : Torus F I → (ι → F) → κ → F),
    Dense T → WallNumerator D T u w →
    (OrbitBounds T w → ∃ g : κ → Torus F I → (ι → F) → F,
      (∀ k, g k ∈ space F I ι D) ∧ (∀ᶠ b in 𝓝[T] 1, ∀ x k, g k b x = u b * w b x k) ∧
      ∃ x k, g k 1 x ≠ 0) ∧
    ∀ {J K : Type} [Fintype J] [Fintype K]
      (α : J → I → ℤ) (m d : J → ℕ) (q : K → J) (n e : K → ℕ),
      OrbitBounds T (fun b x => rootOrderProduct α m d b • w b x) →
      OrbitBounds T (fun b x => rootOrderProduct (α ∘ q) n e b • w b x) →
      CommonOrbitVector F α m d q n e

end Langlands.Endoscopy.Weighted.Unramified

import Langlands.Endoscopy.Weighted.ExtremalHeights

/-! # Restriction of the orders of extremal vectors -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t e

/-- A product of symmetric factors for powers of the listed characters.
The multiplicity of the character and the order of the factor are separate. -/
def rootOrderProduct {F : Type t} [Field F] {I J : Type} [Fintype I] [Fintype J]
    (α : J → I → ℤ) (m d : J → ℕ) (a : Torus F I) : F :=
  ∏ j, ((eval (α j) a : F) ^ m j - ((eval (α j) a : F) ^ m j)⁻¹) ^ d j

/-- Two normalizations of the same generic vector, both continuous and
nonzero at one. The second list may repeat a direction after restriction. -/
def CommonOrbitVector (F : Type t) [Field F] [TopologicalSpace F]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (α : J → I → ℤ) (m d : J → ℕ) (q : K → J) (n e : K → ℕ) : Prop :=
  ∃ (κ : Type) (U : Set (Torus F I)) (v f g : Torus F I → κ → F),
    Dense U ∧ Continuous f ∧ Continuous g ∧ f 1 ≠ 0 ∧ g 1 ≠ 0 ∧
      ∀ᶠ a in 𝓝[U] 1, f a = rootOrderProduct α m d a • v a ∧
        g a = rootOrderProduct (α ∘ q) n e a • v a

/-- Restricting a family of roots to positive multiples of primitive characters
adds their order vectors along each resulting direction. -/
def RootOrdersStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (α : J → I → ℤ) (m : J → ℕ) (q : K → J) (n : K → ℕ),
    (∀ j, Primitive (α j)) → (∀ i j, i ≠ j → ∀ r : ℤ, α i ≠ r • α j) →
    (∀ j, 0 < m j) → (∀ k, 0 < n k) →
    (∀ (d : J → ℕ) (e : K → ℕ), CommonOrbitVector F α m d q n e →
      ∀ j, d j = ∑ k with q k = j, e k) ∧
    ∀ {V : Type e} [AddCommGroup V] [Module ℝ V] (x : J → V) (y : K → V)
      {Λ : Type} (wt : Λ → V →ₗ[ℝ] ℝ), (∀ z, (∀ l, wt l z = 0) → z = 0) →
      (∀ l, ∃ (d : J → ℕ) (e : K → ℕ), (∀ j, (d j : ℝ) = wt l (x j)) ∧
        (∀ k, (e k : ℝ) = wt l (y k)) ∧ CommonOrbitVector F α m d q n e) →
      ∀ j, x j = ∑ k with q k = j, y k

end Langlands.Endoscopy.Weighted.Unramified

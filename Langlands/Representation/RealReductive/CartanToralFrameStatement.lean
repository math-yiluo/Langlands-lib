import Langlands.Representation.RealReductive.CartanRootFrameStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- Toral directions dual to a selection of roots and central coordinates.
The directions indexed by central coordinates are central. The final identity
records the vanishing of the diagonal differential on positive directions. -/
def CartanToralFrameStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (κ : Type) (μ : κ → Dual ℂ R.complexLieAlgebra),
    let L := R.complexLieAlgebra
    let H := R.cartanRootSpace h 0
    let ι := Fin (finrank ℂ L)
    let τ := Fin (finrank ℂ H)
    (∀ z ∈ LieAlgebra.center ℂ L, (∀ j, μ j z = 0) → z = 0) →
    (∃ (c : Basis τ ℂ H) (s : τ → ι ⊕ κ),
      (∀ i k, s i = .inl k → ∀ j, ⁅(c j : L), B.b k⁆ = if j = i then B.b k else 0) ∧
      (∀ i k, s i = .inr k → (c i : L) ∈ LieAlgebra.center ℂ L ∧
        ∀ j, μ k (c j) = if j = i then 1 else 0)) ∧
    ∀ (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (T : Module.End ℂ L), IsUpper B.b (f ∘ B.root) T →
      ∀ x ∈ Fgt B.b (f ∘ B.root) 0, ∀ i, B.b.repr (T ⁅x, B.b i⁆) i = 0

end Langlands.RealReductive

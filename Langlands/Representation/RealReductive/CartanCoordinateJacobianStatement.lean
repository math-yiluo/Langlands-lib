import Langlands.Representation.RealReductive.CartanRootFrameStatement
import Langlands.Representation.RealReductive.CoordinateMinorStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- Factor the Jacobian in a root basis with adapted toral directions.
The positive parameters have zero differential on central directions, and
only the central restrictions of the extra coordinate rows are prescribed. -/
def CartanCoordinateJacobianStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) →
    let L := R.complexLieAlgebra
    let ι := Fin (finrank ℂ L)
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    let τ := Fin (finrank ℂ (R.cartanRootSpace h 0))
    ∀ (n : ℕ) (a : Fin n ≃ {i // w i < 0}) (p : Fin n ≃ {i // 0 < w i})
      (κ : Type) (μ : κ → Dual ℂ L),
      (∀ z ∈ LieAlgebra.center ℂ L, (∀ j, μ j z = 0) → z = 0) →
      let I := Fin n ⊕ Fin n ⊕ τ
      ∃ (C : Basis I ℂ L) (s : τ → ι ⊕ κ),
        (∀ i, C (.inl i) = B.b (a i).val) ∧
        (∀ j, C (.inr (.inl j)) = B.b (p j).val) ∧
        ∀ (J T : Module.End ℂ L) (d : κ → ℂ) (S : L → Fin n → ℂ) (m : L → κ → ℂ),
          IsUpper B.b w T →
          (∀ z ∈ LieAlgebra.center ℂ L, ∀ i, S z i = 0) →
          (∀ z ∈ LieAlgebra.center ℂ L, ∀ k, m z k = d k * μ k z) →
          let δ := Sum.elim (fun i => B.b.repr (T (B.b i)) i) d
          let r := fun (x : L) => Sum.elim (fun i => B.b.repr (T ⁅x - P x, B.b i⁆) i) (m x)
          let q := fun (x : L) => Sum.elim (fun i => B.b.repr (J (P x)) (a i).val)
            (Sum.elim (S x) (r x ∘ s))
          (Matrix.of fun i j : I => q (C j) i).det = coordinateMinor B.b (fun i => w i < 0) J *
            (Matrix.of fun i j => S (B.b (p j).val) i).det * ∏ k, δ (s k)

end Langlands.RealReductive

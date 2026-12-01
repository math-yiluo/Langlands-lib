import Langlands.AbelianScheme.CurveJacobianPair

/-! # Difference sum maps on Hilbert schemes of points of a curve -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- **Difference sum maps.** Let `c : C ⟶ Spec k` be a smooth proper geometrically connected
curve over a field, `B` an abelian variety over `k` and `φ : C ×_k C ⟶ B` a morphism over `k`
(with `C ×_k C` over `k` through the first projection). For every `d` and every scheme `H`
representing the Hilbert functor `Hilb^d_{C/k}`, there is a morphism `Ψ : H ×_k H ⟶ B` over `k`
sending a pair of split divisors `(Σᵢ [xᵢ], Σᵢ [yᵢ])` to `Σᵢ φ(xᵢ, yᵢ)`: for every `k`-scheme
`T`, all `T`-points `x₁, …, x_d, y₁, …, y_d` of `C` and the points `D, E` of `Hilb^d_{C/k}(T)`
whose ideal sheaves are the products of the ideal sheaves of the graphs of the `xᵢ`,
respectively of the `yᵢ`, the `T`-point `(D, E)` of `H ×_k H` is sent to the sum (written
multiplicatively in the group `B(T)`) of the `T`-points `φ ∘ (xᵢ, yᵢ)`. -/
def CurveHilbertDifferenceSumStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (B : AbelianScheme (Spec (.of k))) (φ : pullback c c ⟶ B.X.left)
    (hφ : φ ≫ B.X.hom = pullback.fst c c ≫ c)
    (d : ℕ) (H : Over (Spec (.of k))) (e : (hilbertPresheaf c d).RepresentableBy H),
    ∃ Ψ : H ⊗ H ⟶ B.X, ∀ (T : Over (Spec (.of k))) (x y : Fin d → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
      (D E : (hilbertPresheaf c d).obj (.op T)),
      D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
      E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
      lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ =
        ∏ i, Over.homMk (V := B.X) (pullback.lift (x i) (y i) ((hx i).trans (hy i).symm) ≫ φ)
          (by rw [Category.assoc, hφ, pullback.lift_fst_assoc, hx i])

end Langlands.AbelianScheme

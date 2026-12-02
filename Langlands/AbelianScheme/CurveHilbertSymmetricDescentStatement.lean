import Langlands.AbelianScheme.CurveJacobianPair

/-! # Descent of symmetric families of morphisms to Hilbert schemes of points of a curve -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.AbelianScheme

/-- **Symmetric families descend to `Hilb^d`.** Let `c : C ⟶ Spec k` be a smooth proper
geometrically connected curve over a field, `H` a `k`-scheme representing the Hilbert functor
`Hilb^d_{C/k}`, and `S`, `Z` two `k`-schemes with `Z` separated. Let `G` assign to every
`k`-scheme `T`, every family `x = (x₁, …, x_d)` of `T`-points of `C` and every `T`-point `s` of
`S` a `T`-point `G T x s` of `Z`, compatibly with base change in `T` and invariantly under
permutations of the `xᵢ`. Then there is a unique morphism `Ψ : H ×_k S ⟶ Z` over `k` sending
`(Σᵢ [xᵢ], s)` to `G T x s`: for every `T`, `x`, `s` and every point `D` of `Hilb^d_{C/k}(T)`
whose ideal sheaf is the product of the ideal sheaves of the graphs of the `xᵢ`, the `T`-point
`(D, s)` of `H ×_k S` is sent to `G T x s`. -/
def CurveHilbertSymmetricDescentStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (d : ℕ) (H : Over (Spec (.of k))) (e : (hilbertPresheaf c d).RepresentableBy H)
    (S Z : Over (Spec (.of k))) [IsSeparated Z.hom]
    (G : ∀ (T : Over (Spec (.of k))) (x : Fin d → (T.left ⟶ C)), (∀ i, x i ≫ c = T.hom) →
      (T ⟶ S) → (T ⟶ Z)),
    (∀ (T T' : Over (Spec (.of k))) (f : T' ⟶ T) (x : Fin d → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom) (s : T ⟶ S),
      f ≫ G T x hx s =
        G T' (fun i ↦ f.left ≫ x i) (fun i ↦ by rw [Category.assoc, hx i, Over.w f])
          (f ≫ s)) →
    (∀ (T : Over (Spec (.of k))) (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom)
      (s : T ⟶ S) (σ : Equiv.Perm (Fin d)),
      G T (x ∘ σ) (fun i ↦ hx (σ i)) s = G T x hx s) →
    ∃! Ψ : H ⊗ S ⟶ Z, ∀ (T : Over (Spec (.of k))) (x : Fin d → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom) (s : T ⟶ S) (D : (hilbertPresheaf c d).obj (.op T)),
      D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
      lift (e.homEquiv.symm D) s ≫ Ψ = G T x hx s

end Langlands.AbelianScheme

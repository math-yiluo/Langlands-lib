import Langlands.AbelianScheme.CurveJacobianPair

/-! # Morphisms from Hilbert schemes of a curve to abelian varieties and linear equivalence -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- **Morphisms to abelian varieties are constant on linear systems.** Let
`c : C ⟶ Spec k` be a smooth proper geometrically connected curve over a field, `H` a scheme
representing the Hilbert functor `Hilb^d_{C/k}`, `B` an abelian variety over `k`, `Y` a
`k`-scheme and `s : H ×_k Y ⟶ B` a morphism over `k`. Let `K` be an algebraically closed field
over `k`, `T = Spec K`, and let `D = Σᵢ [xᵢ]` and `D' = Σᵢ [x'ᵢ]` be split divisors of degree
`d` on `C_K` (points of `Hilb^d_{C/k}(T)` whose ideal sheaves are the products of the ideal
sheaves of the graphs of `K`-points `xᵢ`, respectively `x'ᵢ`, of `C`). If `D` and `D'` are
linearly equivalent, i.e. the products of the classes `𝒪([xᵢ])`, respectively `𝒪([x'ᵢ])`, in
`Pic (C_K)` agree, then `s(D, y) = s(D', y)` for every `T`-point `y` of `Y`. -/
def CurveHilbertLinearEquivalenceStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (d : ℕ) (H : Over (Spec (.of k))) (e : (hilbertPresheaf c d).RepresentableBy H)
    (B : AbelianScheme (Spec (.of k))) (Y : Over (Spec (.of k))) (s : H ⊗ Y ⟶ B.X)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (T : Over (Spec (.of k))),
    T = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
    ∀ (x x' : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) (hx' : ∀ i, x' i ≫ c = T.hom)
      (D D' : (hilbertPresheaf c d).obj (.op T)) (y : T ⟶ Y),
      D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
      D'.1 = ∏ i, (curveGraphDivisor c (x' i) (hx' i)).1 →
      ∏ i, abelClass c (curveGraphDivisor c (x i) (hx i)) =
        ∏ i, abelClass c (curveGraphDivisor c (x' i) (hx' i)) →
      lift (e.homEquiv.symm D) y ≫ s = lift (e.homEquiv.symm D') y ≫ s

end Langlands.AbelianScheme

import Langlands.AbelianScheme.CurveJacobianPair

/-! # The degree-zero Picard scheme of a curve as a quotient of pairs of divisors -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

/-- **The Abel difference map is a quotient map.** Let `c : C ⟶ Spec k` be a smooth proper
geometrically connected curve over a field and `J` a `k`-scheme representing the degree-zero
Picard functor `Pic^0_{C/k}` by `r`. There is `d₀` such that for every `d ≥ d₀`, every scheme
`H` representing `Hilb^d_{C/k}` and every separated `k`-scheme `Z`, a morphism
`Ψ : H ×_k H ⟶ Z` over `k` factors through the Abel difference map
`H ×_k H ⟶ J`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`, as soon as it is constant on its geometric fibres.

Precisely: suppose that for every algebraically closed field `K` over `k`, `T = Spec K`, and all
split divisors `D = Σ [xᵢ]`, `E = Σ [yᵢ]`, `D' = Σ [x'ᵢ]`, `E' = Σ [y'ᵢ]` of degree `d` on
`C_K` with `𝒪(D) ⊗ 𝒪(E)⁻¹ ≅ 𝒪(D') ⊗ 𝒪(E')⁻¹` (computed as products of the classes of the
graphs in `Pic (C_K)`), `Ψ(D, E) = Ψ(D', E')`. Then there is `f : J ⟶ Z` such that for every
`k`-scheme `T`, all split divisors `D = Σ [xᵢ]` and `E = Σ [yᵢ]` of degree `d` on `C_T` and
every degree-zero class `L` on `C_T` equal to `𝒪(D) ⊗ 𝒪(E)⁻¹`, the point of `J` classifying
`L` (through the sheafification map and `r`) is sent by `f` to `Ψ(D, E)`. -/
def CurveAbelDifferenceQuotientStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
    (J : Over (Spec (.of k))) (r : (picardFunctorDegree c 0).obj.RepresentableBy J),
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → ∀ (H : Over (Spec (.of k)))
      (e : (hilbertPresheaf c d).RepresentableBy H) (Z : Over (Spec (.of k))),
      IsSeparated Z.hom → ∀ Ψ : H ⊗ H ⟶ Z,
      (∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (T : Over (Spec (.of k))),
        T = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
        ∀ (x y x' y' : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom)
          (hy : ∀ i, y i ≫ c = T.hom) (hx' : ∀ i, x' i ≫ c = T.hom)
          (hy' : ∀ i, y' i ≫ c = T.hom) (D E D' E' : (hilbertPresheaf c d).obj (.op T)),
          D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
          E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
          D'.1 = ∏ i, (curveGraphDivisor c (x' i) (hx' i)).1 →
          E'.1 = ∏ i, (curveGraphDivisor c (y' i) (hy' i)).1 →
          (∏ i, abelClass c (curveGraphDivisor c (x i) (hx i))) *
              (∏ i, abelClass c (curveGraphDivisor c (y i) (hy i)))⁻¹ =
            (∏ i, abelClass c (curveGraphDivisor c (x' i) (hx' i))) *
              (∏ i, abelClass c (curveGraphDivisor c (y' i) (hy' i)))⁻¹ →
          lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ =
            lift (e.homEquiv.symm D') (e.homEquiv.symm E') ≫ Ψ) →
      ∃ f : J ⟶ Z, ∀ (T : Over (Spec (.of k))) (x y : Fin d → (T.left ⟶ C))
        (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
        (D E : (hilbertPresheaf c d).obj (.op T)),
        D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
        E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
        ∀ L : (picardSubfunctorDegree c 0).toFunctor.obj (.op T),
          L.1 = (∏ i, abelClass c (curveGraphDivisor c (x i) (hx i))) *
              (∏ i, abelClass c (curveGraphDivisor c (y i) (hy i)))⁻¹ →
          r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
              (picardSubfunctorDegree c 0).toFunctor).app (.op T) L) ≫ f =
            lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ

end Langlands.AbelianScheme

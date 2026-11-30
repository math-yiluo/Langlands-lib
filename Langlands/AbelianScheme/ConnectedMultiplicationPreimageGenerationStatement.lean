import Langlands.AbelianScheme.CurveDifference
import Langlands.AbelianScheme.MultiplicationSpecialization

/-! # Curves with geometrically connected multiplication preimages generate -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A curve on an abelian variety whose preimages under multiplication by integers prime to
the characteristic are geometrically connected generates the abelian variety. Let `k` be a
field, `A` an abelian variety over `k`, `c : C ⟶ Spec k` a smooth proper geometrically
connected curve and `i : C ⟶ A` a `k`-morphism such that, for every natural number `n` with
`(n : k) ≠ 0`, the fibre product `A ×_{[n], A, i} C` of multiplication by `n` and `i` is
geometrically connected over `k`. Then every homomorphism `f : B ⟶ A` of abelian varieties
through which the difference map `(P₁, P₂) ↦ i(P₁) - i(P₂)` of `C ×_k C` factors is
surjective. This is the final step of the proof of Theorem 10.1 in Milne,
*Jacobian varieties*. -/
def ConnectedMultiplicationPreimageGenerationStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : AbelianScheme (Spec (.of k))) (C : Scheme.{u})
    (c : C ⟶ Spec (.of k)) (i : C ⟶ A.X.left) (hi : i ≫ A.X.hom = c),
    IsSmoothProperCurve c →
      (∀ n : ℕ, (n : k) ≠ 0 →
        GeometricallyConnected (pullback.snd (hom (multiplication A n)) i ≫ c)) →
      ∀ (B : AbelianScheme (Spec (.of k))) (f : B ⟶ A) (ψ : pullback c c ⟶ B.X.left),
        ψ ≫ hom f = curveDifference A c i hi → Surjective (hom f)

end Langlands.AbelianScheme

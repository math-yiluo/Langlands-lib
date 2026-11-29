import Langlands.AbelianScheme.CurveAlbanese

/-! # Abelian varieties over infinite fields are quotients of Jacobians -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Every abelian variety over an infinite field is a quotient of a Jacobian (Milne,
*Jacobian varieties*, Theorem 10.1). Let `k` be an infinite field and `A` an abelian
variety over `k`. Then there are a smooth proper geometrically connected curve `C` over
`k`, an abelian variety `J` with a morphism `F : C ×_k C ⟶ J` having the Albanese property
of `C` (so `J` is the Jacobian of `C`), and a homomorphism `f : J ⟶ A` whose underlying
morphism of schemes is surjective. -/
def JacobianQuotientStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (A : AbelianScheme (Spec (.of k))),
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)) (J : AbelianScheme (Spec (.of k)))
      (F : pullback c c ⟶ J.X.left) (f : J ⟶ A),
      IsSmoothProperCurve c ∧ IsAlbanese c J F ∧ Surjective (hom f)

end Langlands.AbelianScheme

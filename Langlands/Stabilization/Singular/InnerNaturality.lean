import Langlands.Stabilization.Singular.InnerFundamental
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctor

/-! # Naturality on character groups of dual centres -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The map on algebraic fundamental groups is computed by any factorization
on geometric tori up to conjugacy in the target. Such factorizations exist
even with both maximal tori prescribed. -/
def ConjugateFactorizationStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (P J : GroupScheme (Spec (CommRingCat.of k))) (a : Choice k P) (c : Choice k J)
    (j : P ⟶ J),
    let B := GroupScheme.baseChange (algebraBaseMap k E)
    let C := CommGroupScheme.baseChange (algebraBaseMap k E)
    let M := fun q : C.obj a.torus ⟶ C.obj c.torus =>
      HomConjugate (B.map a.inclusion ≫ B.map j) (CommGroupScheme.groupHom q ≫ B.map c.inclusion)
    (∃ q, M q) ∧ ∀ q, M q → ∀ ν : a.lattice E,
      a.mapTo E c j (a.projection E ν) = c.projection E (ν ≫ q)

/-- Matching-compatible equivalences intertwine the maps induced by a square
commuting up to geometric conjugacy. -/
def InnerNaturalityStatement : Prop :=
  ConjugateFactorizationStatement.{u} ∧
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (P I J G : GroupScheme (Spec (CommRingCat.of k)))
    (a : Choice k P) (b : Choice k I) (c : Choice k J) (d : Choice k G)
    (j : P ⟶ J) (i : I ⟶ G),
    let B := GroupScheme.baseChange (algebraBaseMap k E)
    ∀ (φ : B.obj P ≅ B.obj I) (ψ : B.obj J ≅ B.obj G),
      HomConjugate (B.map j ≫ ψ.hom) (φ.hom ≫ B.map i) →
      ∀ (p : a.atChoice E ≃ₗ[ℤ] b.atChoice E) (w : c.atChoice E ≃ₗ[ℤ] d.atChoice E),
        (∀ t, MatchesTori E a b φ t → ∀ ν : a.lattice E,
          p (a.projection E ν) = b.projection E (ν ≫ t.hom)) →
        (∀ s, MatchesTori E c d ψ s → ∀ ξ : c.lattice E,
          w (c.projection E ξ) = d.projection E (ξ ≫ s.hom)) →
        ∀ x, w (a.mapTo E c j x) = b.mapTo E d i (p x)

end Langlands.Stabilization.Singular

import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugators

/-! # The character group of the dual centre under inner twisting -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] (E : Type u) [Field E] [Algebra k E]
  {J G : GroupScheme (Spec (CommRingCat.of k))}

/-- Every Galois conjugate of the geometric isomorphism is conjugate to it
by a point in the target. -/
def IsInnerGeometric (φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj J ≅
    (GroupScheme.baseChange (algebraBaseMap k E)).obj G) : Prop :=
  ∀ σ : E ≃ₐ[k] E, HomConjugate φ.hom
    ((descentBaseChangeIso _ _ (galoisBaseMap_over k E σ) J).inv ≫
      (GroupScheme.baseChange (galoisBaseMap k E σ)).map φ.hom ≫
      (descentBaseChangeIso _ _ (galoisBaseMap_over k E σ) G).hom)

/-- Two chosen geometric maximal tori are matched through the isomorphism
up to conjugation in the target group. -/
def MatchesTori (a : Choice k J) (b : Choice k G)
    (φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj J ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G)
    (t : (CommGroupScheme.baseChange (algebraBaseMap k E)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap k E)).obj b.torus) : Prop :=
  HomConjugate ((GroupScheme.baseChange (algebraBaseMap k E)).map a.inclusion ≫ φ.hom)
    (CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange (algebraBaseMap k E)).map b.inclusion)

/-- The effect of an inner twist on the fundamental group is a Galois-equivariant
linear equivalence computed by every matching of the chosen geometric tori. -/
def InnerFundamentalStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (J G : GroupScheme (Spec (CommRingCat.of k))) (a : Choice k J) (b : Choice k G)
    (φ : (GroupScheme.baseChange (algebraBaseMap k E)).obj J ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G),
    IsInnerGeometric E φ →
    (∃ t, MatchesTori E a b φ t) ∧
    ∃! e : a.atChoice E ≃ₗ[ℤ] b.atChoice E,
      (∀ t, MatchesTori E a b φ t → ∀ ν : a.lattice E,
        e (a.projection E ν) = b.projection E (ν ≫ t.hom)) ∧
      ∀ (σ : E ≃ₐ[k] E) (x : a.atChoice E),
        e (a.galoisRepresentation E σ x) = b.galoisRepresentation E σ (e x)

end Langlands.Stabilization.Singular

import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion

/-! # Isomorphisms and composites of closed immersions and immersions on affine tests -/

universe u v

open CategoryTheory

namespace Langlands

/-- Stability of closed immersions and immersions on affine tests under the operations used to
compare affine Grassmannians: for natural transformations between functors on commutative
`k`-algebras,
* an isomorphism is a closed immersion on affine tests;
* a composite of two closed immersions on affine tests is one;
* an immersion on affine tests followed by a closed immersion on affine tests is an immersion
  on affine tests. -/
def AffineImmersionCompStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {F F' F'' : CommAlgCat.{u} k ⥤ Type v},
    (∀ α : F' ⟶ F, IsIso α → IsClosedImmersionOnAffines α) ∧
    (∀ (α : F'' ⟶ F') (β : F' ⟶ F), IsClosedImmersionOnAffines α →
      IsClosedImmersionOnAffines β → IsClosedImmersionOnAffines (α ≫ β)) ∧
    (∀ (α : F'' ⟶ F') (β : F' ⟶ F), IsImmersionOnAffines α →
      IsClosedImmersionOnAffines β → IsImmersionOnAffines (α ≫ β))

end Langlands

import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# Weak étaleness of the generic points of the strict target trait

The strict target trait `S^nr = Spec R^nr` (`endStrictTrait`) has the generic point
`Spec K^nr ⟶ S^nr` (`strictTraitGenericPoint`), where `K^nr` is `endUnramifiedField k`, and the
geometric generic point `Spec Ω_s ⟶ Spec K^nr`, where `Ω_s` is `endGenericClosure k`. This module
states, as `StrictTraitGenericPointsWeaklyEtaleStatement`, that both morphisms are weakly étale.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **The generic points of the strict target trait are weakly étale**: for every field `k`, the
generic point `Spec K^nr ⟶ S^nr` of the strict target trait and the morphism
`Spec Ω_s ⟶ Spec K^nr` of the inclusion of `K^nr` in the separable generic closure `Ω_s` are
weakly étale morphisms of schemes. -/
def StrictTraitGenericPointsWeaklyEtaleStatement : Prop :=
  ∀ (k : Type u) [Field k],
    WeaklyEtale (strictTraitGenericPoint k) ∧
      WeaklyEtale (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k))))

end Langlands.Henniart.Laumon

import Langlands.GroupScheme.AlgebraicFundamentalGroup

/-! # The fundamental group action over a splitting field of a maximal torus -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Splitting any rational maximal torus suffices for the absolute action on
the algebraic fundamental group to descend through restriction. -/
def FundamentalSplittingActionStatement : Prop :=
  ∀ (k E Ω : Type u) [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    [IsGalois k E] [IsSepClosure k Ω]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G),
    IsMaximalTorus (T := T) i →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k E)).obj T).toGrp →
    ∃! ρ : Representation ℤ (E ≃ₐ[k] E) (fundamentalGroup k G Ω hG),
      fundamentalGroupGalois k G Ω hG = ρ.comp (AlgEquiv.restrictNormalHom E)

end Langlands.Stabilization.Ordinary.Local

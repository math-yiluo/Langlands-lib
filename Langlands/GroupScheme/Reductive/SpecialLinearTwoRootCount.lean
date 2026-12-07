import Langlands.Geometry.Building.SU3Regression.LieDimension
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank
import Langlands.GroupScheme.SpecialLinearSimplyConnected

/-! # The two roots of `SL₂`

* `SpecialLinear.lieDimension_fin_two`: the Lie algebra of `SL₂` has dimension `3` (the case
  `n = 2` of `SpecialLinear.lieDimension_groupScheme`).
* `SpecialLinear.card_rootIndex_fin_two`: every split pinning of `SL₂` over a field has exactly
  two roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SpecialLinear

set_option autoImplicit false

/-- The Lie algebra of `SL₂` over a field has dimension `3`. -/
theorem lieDimension_fin_two (k : Type u) [Field k] :
    Lie.dimension (groupScheme (Fin 2) (CommRingCat.of k)) = 3 := by
  rw [lieDimension_groupScheme (Fin 2) k, Fintype.card_fin]
  norm_num

/-- **`SL₂` has exactly two roots.** For every field `k` and every split pinning `p` of
`SL₂` over `k`, the root index type of `p` has exactly two elements. The Lie algebra has
dimension `3`, which is the dimension `r` of the split maximal torus plus the number `N` of
roots; since `SL₂` is simply connected, `r` is the number of simple roots, so `r ≤ N`, and
`r ≥ 1` as soon as there is a root. Hence `r = 1` and `N = 2`. -/
theorem card_rootIndex_fin_two {k : Type u} [Field k]
    (p : SplitPinning (groupScheme (Fin 2) (CommRingCat.of k))) :
    Nat.card p.rootIndex = 2 := by
  classical
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have hdim := p.isRootDatum.finrank_lie_eq_torus_add_card p.isConnectedReductive
    p.isSplitTorus p.isMaximalTorus
  have hG : Lie.dimension (groupScheme (Fin 2) (CommRingCat.of k)) = 3 := lieDimension_fin_two k
  have hT : Lie.dimension p.torus.toGrp = Nat.card p.base.support :=
    p.torusDimension_eq_card_base_of_isSimplyConnected (isSimplyConnected (Fin 2) k)
  change Lie.dimension (groupScheme (Fin 2) (CommRingCat.of k)) =
    Lie.dimension p.torus.toGrp + Nat.card p.rootIndex at hdim
  have hle : Nat.card p.base.support ≤ Nat.card p.rootIndex :=
    Finite.card_subtype_le _
  have hpos : 0 < Nat.card p.rootIndex → 0 < Nat.card p.base.support := by
    intro h
    have : Nonempty p.rootIndex := (Nat.card_pos_iff.mp h).1
    obtain ⟨i, hi⟩ := p.base.support_nonempty
    exact Nat.card_pos_iff.mpr ⟨⟨⟨i, hi⟩⟩, inferInstance⟩
  omega

end Langlands.GroupScheme.SpecialLinear

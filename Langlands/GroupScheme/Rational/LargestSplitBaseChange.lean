import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Rational.QuasiSplitCentralizerTorus

/-! # The split part of a centralizer torus after field extension -/

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : CommGroupScheme (Spec (CommRingCat.of ℓ))}

/-- If `T` represents the centralizer of a split torus `S` through `s`, then after a field
extension the centralizer of the largest split subtorus of `T` is contained in `T`. -/
theorem IsLargestSplitSubtorus.torusCentralizer_baseChange_le
    (hS : IsSplitTorus S.toGrp) (s : S.toGrp ⟶ T.toGrp) (t : T.toGrp ⟶ G)
    (hrep : (torusCentralizer (s ≫ t)).IsRepresentedBy t)
    {a : A.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp}
    (ha : IsLargestSplitSubtorus a) :
    torusCentralizer (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) ≤
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) := by
  obtain ⟨c, hc, -⟩ := ha.2 ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj S)
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map s) (hS.baseChange (algebraBaseMap k ℓ))
  have h1 : torusCentralizer (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) ≤
      torusCentralizer (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj S)
        ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (s ≫ t)) :=
    torusCentralizer_le_of_factor _ _ c (by simp only [Functor.map_comp, ← hc, Category.assoc])
  have h2 := hrep.baseChange (algebraBaseMap k ℓ)
  rw [← torusCentralizer_baseChange (algebraBaseMap k ℓ) (s ≫ t)] at h2
  exact h1.trans h2.2.ge

/-- After a field extension, the largest split subtorus of a torus representing the
centralizer of a split torus is a maximal split torus of the base-changed group. -/
theorem IsLargestSplitSubtorus.isMaximalSplitTorus_baseChange
    (hS : IsSplitTorus S.toGrp) (s : S.toGrp ⟶ T.toGrp) (t : T.toGrp ⟶ G)
    (ht : IsClosedSubgroup t) (hrep : (torusCentralizer (s ≫ t)).IsRepresentedBy t)
    {a : A.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp}
    (ha : IsLargestSplitSubtorus a) :
    IsMaximalSplitTorus (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) := by
  have hj : IsClosedSubgroup (H := ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp)
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) :=
    ht.baseChange (algebraBaseMap k ℓ)
  exact ha.isMaximalSplitTorus.comp_of_torusCentralizer_le_range hj
    (ha.torusCentralizer_baseChange_le hS s t hrep)

/-- After a field extension, the base-changed torus represents the centralizer of its largest
split subtorus. -/
theorem IsLargestSplitSubtorus.torusCentralizer_baseChange_isRepresentedBy
    (hS : IsSplitTorus S.toGrp) (s : S.toGrp ⟶ T.toGrp) (t : T.toGrp ⟶ G)
    (hrep : (torusCentralizer (s ≫ t)).IsRepresentedBy t)
    {a : A.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp}
    (ha : IsLargestSplitSubtorus a) :
    (torusCentralizer (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) :=
  ⟨(hrep.baseChange (algebraBaseMap k ℓ)).1,
    le_antisymm (range_le_torusCentralizer_of_factor
      (B := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
      (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t)
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) a rfl)
      (ha.torusCentralizer_baseChange_le hS s t hrep)⟩

/-- The base change of a torus representing the centralizer of a split torus, as the torus
presentation of the centralizer of the largest split subtorus of that base change. Its torus
and inclusion are the base changes of the given torus and inclusion. -/
noncomputable def TorusCentralizerTorusData.ofLargestSplitBaseChange
    (hS : IsSplitTorus S.toGrp) (s : S.toGrp ⟶ T.toGrp) (t : T.toGrp ⟶ G)
    (hT : IsTorus T.toGrp) (ht : IsClosedSubgroup t)
    (hrep : (torusCentralizer (s ≫ t)).IsRepresentedBy t)
    {a : A.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp}
    (ha : IsLargestSplitSubtorus a) :
    TorusCentralizerTorusData (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t) where
  torus := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T
  inclusion := (GroupScheme.baseChange (algebraBaseMap k ℓ)).map t
  isTorus := hT.baseChange
  isClosedSubgroup := ht.baseChange (algebraBaseMap k ℓ)
  represents := ha.torusCentralizer_baseChange_isRepresentedBy hS s t hrep

end Langlands.GroupScheme

import Langlands.GroupScheme.Rational.FiniteFieldBorelSylow
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy

/-! # Normal `p`-subgroups of finite reductive groups in the defining characteristic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- In the rational points of a connected reductive group over a finite field `k`, every normal
`p`-subgroup is trivial, `p` the characteristic of `k`. -/
theorem IsConnectedReductive.normal_pGroup_eq_bot {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (H : Subgroup (rationalPoints G)) [H.Normal] (hH : IsPGroup (ringChar k) H) : H = ⊥ := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Finite (rationalPoints G) := finite_rationalPoints_of_finite_field G
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  obtain ⟨A, a, ha, C, c, hc, hclosed, hC⟩ :=
    (finiteFieldQuasiSplit k G hG).exists_maximalSplitTorus_with_torusCentralizer
      dynamicCentralizerReductive parabolicDynamic
  obtain ⟨ν, hν⟩ := ha.isSplitSubtorus.1.exists_genericCocharacter a
  have hν' : IsGenericCocharacter a (-ν) := fun α hα => by
    rw [map_neg]
    exact neg_ne_zero.mpr (hν α hα)
  have hplus := hH.le_sylow_of_normal
    (genericUnipotentSylowOfTorusCentralizer hG A a ha ν c hc hclosed hC hν)
  have hminus := hH.le_sylow_of_normal
    (genericUnipotentSylowOfTorusCentralizer hG A a ha (-ν) c hc hclosed hC hν')
  rw [eq_bot_iff]
  intro h hh
  rw [Subgroup.mem_bot]
  have hp : h ∈ RationalPoint.unipotent (CommGroupScheme.groupHom ν ≫ a) := hplus hh
  have hm : h ∈ RationalPoint.unipotent (CommGroupScheme.groupHom (-ν) ≫ a) := hminus hh
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hm
  exact Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic _ hm
    (RationalPoint.unipotent_le_parabolic _ hp)

end Langlands.GroupScheme

import Langlands.Representation.CuspidalInduction.ProperExit
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalPointFamily

/-! At a proper standard wall use a missing simple root to show
properness as a subgroup functor. The dynamic comparison identifies
both rational point subgroups of our Jacquet test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Aubert.General.RationalPointFamily
universe u
variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}

theorem standard_pair (hG : IsConnectedReductive G) [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] {J : Finset (SimpleRoot i ν)} (hj : J ≠ Finset.univ) :
    ProperPair G (parabolic i ν J) (unipotent i ν J) := by
  classical
  let _ : Smooth G.X.hom := hG.smooth
  have miss : ¬ ∀ a, a ∈ J := fun h => hj (Finset.eq_univ_of_forall h)
  obtain ⟨a,ha⟩ := not_forall.mp miss
  obtain ⟨⟨z,hz⟩,cmp⟩ := standardCocharacter F G hG S i hi ν hν _ (rootSet_subset i ν J)
  have pos : 0 < latticePairing S a.val z :=
    hz.2.2 a.val a.property ((val_mem_rootSet i ν J a).not.mpr ha)
  have neg := (relativeRootSystem F G hG S i hi).neg_mem_relativeRoots i
    hi.isSplitSubtorus.1 a.property.1.1
  have ne := RelativeRoot.negativeParabolic_ne_top i hi.isSplitSubtorus.1 neg (-z)
    (by simpa using pos)
  rw [neg_neg] at ne
  change ProperPair G ((standardParabolic i ν (rootSet i ν J)).carrier (Over.mk (𝟙 _)))
    ((standardUnipotent i ν (rootSet i ν J)).carrier (Over.mk (𝟙 _)))
  rw [(cmp z hz).1,(cmp z hz).2.2]
  exact geometric_radical hG _ ne

end CuspidalInduction.RootMotion

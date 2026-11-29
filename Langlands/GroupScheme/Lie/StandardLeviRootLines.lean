import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Rational.StandardLeviStandardFamiliesProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Actual root lines of a derived standard Levi in the ambient Lie algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G M D : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom D.X.hom]

/-- The actual tangent map of the derived standard Levi sends each root line
into the matched ambient root line. -/
theorem StandardLeviDerivedPinning.targetMapLinear_mem_ambient_rootLine
    {p : SplitPinning G} {ν : cocharacterLattice p.torus} {j : M ⟶ G} {i : D ⟶ M}
    (d : StandardLeviDerivedPinning p ν j i)
    (hd : d.face.weightMap = characterPrecompInt d.torusMap)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j)
    (a : d.pinning.rootIndex) {x : Additive (lieKernel D k)}
    (hx : x ∈ weightSpace d.pinning.inclusion (d.pinning.rootDatum.root a)) :
    Lie.targetMapLinear (i ≫ j) k x ∈ weightSpace p.inclusion
      (p.rootDatum.root (d.face.indexEquiv a).val) := by
  let c := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hjT : (torusCentralizer c).IsRepresentedBy j :=
    (torusCentralizer_gm_eq_dynamicCentralizer c).symm ▸ hj
  have hjc := isSplitTorus_gm.isClosedSubgroup_torusCentralizer c hjT
  let := hjc.isAffineHom
  let := hjc.locallyOfFiniteType
  let t := hjT.liftOfLE p.inclusion
    (range_le_torusCentralizer_of_factor c p.inclusion (CommGroupScheme.groupHom ν) rfl)
  have ht : t ≫ j = p.inclusion := hjT.liftOfLE_comp _ _
  let q := d.pinning
  have hcomp : q.inclusion ≫ i = CommGroupScheme.groupHom d.torusMap ≫ t := by
    apply hjT.hom_ext
    simpa only [Category.assoc, ht, q] using d.square.symm
  have h : Lie.targetMapLinear i k x ∈
      weightSpace (CommGroupScheme.groupHom d.torusMap ≫ t) (q.rootDatum.root a) := by
    rw [← hcomp]
    exact targetMapLinear_mem_weightSpace q.inclusion i hx
  rw [weightSpace_comp_eq_iSup_fiber p.isSplitTorus q.isSplitTorus] at h
  have hroots := relativeRoots_centralizer_factor dynamicLie p.inclusion t j ht ν hj
  rw [relativeRoots_eq_roots, relativeRoots_eq_roots] at hroots
  let α := p.rootDatum.root (d.face.indexEquiv a).val
  have hle : (⨆ (β : characterLattice p.torus)
        (_ : d.torusMap ≫ β = q.rootDatum.root a), weightSpace t β) ≤ weightSpace t α := by
    refine iSup₂_le fun β hβ => ?_
    by_cases hz : weightSpace t β = ⊥
    · rw [hz]
      exact bot_le
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [Limits.comp_zero] at hβ
      exact q.rootDatum.ne_zero a hβ.symm
    have hroot : β ∈ roots t := ⟨hβ0, hz⟩
    rw [hroots] at hroot
    obtain ⟨b, rfl⟩ := p.isRootDatum.2.1.symm ▸ hroot.1
    have hzero : p.rootDatum.root' b ν = 0 := by
      change p.rootDatum.toLinearMap (p.rootDatum.root b) ν = 0
      rw [p.isRootDatum.1]
      exact hroot.2
    obtain ⟨a', ha'⟩ := d.face.exists_index hzero
    have he : q.rootDatum.root a' = q.rootDatum.root a := by
      rw [d.face.root_eq, hd, characterPrecompInt_apply, ha']
      exact hβ
    have hsame : a' = a := q.rootDatum.root.injective he
    rw [hsame] at ha'
    rw [← ha']
  have hG := targetMapLinear_mem_weightSpace t j (hle h)
  rw [ht] at hG
  simpa only [Lie.targetMapLinear_comp, LinearMap.comp_apply] using hG

/-- The derived subgroup of the centralizer of a dominant cocharacter admits a
standard pinning whose face weight map is restriction of characters along the
actual torus inclusion and whose numbered simple vertices agree with the
zero-face root correspondence. For the same pinning, every root line maps
under the differential of the inclusion into the matched ambient zero-face
root line. If the ambient group is simply connected, so is the derived
subgroup. -/
def StandardLeviRootLinesStatement : Prop :=
  ∀ (k : Type u) [Field k] (G M D : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom D.X.hom] [LocallyOfFiniteType D.X.hom] (p : SplitPinning G)
    (ν : cocharacterLattice p.torus), (∀ a : p.base.support, 0 ≤ p.rootDatum.root' a.val ν) →
    ∀ (j : M ⟶ G), (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j →
    ∀ (i : D ⟶ M), IsDerivedSubgroup i →
      ∃ d : StandardLeviDerivedPinning p ν j i,
        d.face.weightMap = characterPrecompInt d.torusMap ∧
        (∀ a : d.pinning.base.support, (d.face.indexEquiv a.val).val = (d.vertices a).val.val) ∧
        (∀ (a : d.pinning.rootIndex) (x : Additive (lieKernel D k)),
          x ∈ weightSpace d.pinning.inclusion (d.pinning.rootDatum.root a) →
          Lie.targetMapLinear (i ≫ j) k x ∈ weightSpace p.inclusion
            (p.rootDatum.root (d.face.indexEquiv a).val)) ∧
        (IsSimplyConnected G → IsSimplyConnected D)

theorem standardLeviRootLines : StandardLeviRootLinesStatement.{u} := by
  intro k _ G M D _ _ _ _ p ν hν j hj i hi
  obtain ⟨⟨d, hd, hv⟩, hsc⟩ := p.standardLeviDerivedPinning_with_face ν hν j hj i hi
  exact ⟨d, hd, hv, fun a _ hx => d.targetMapLinear_mem_ambient_rootLine hd hj a hx, hsc⟩

end Langlands.GroupScheme

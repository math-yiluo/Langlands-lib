import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.LocalModelChamber
import Langlands.GroupScheme.SplitExistence.ChevalleyLieDataRestriction
import Langlands.GroupScheme.SplitExistence.ChevalleyLieExistence
import Langlands.GroupScheme.SplitExistence.Retraction

/-! # Integral Chevalley matrices common to two systems of Levi coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme.SplitExistence Matrix
open scoped CategoryTheory.MonObj

universe u v i x y

namespace Langlands.Endoscopy.Weighted.LeviCoordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : BasedDatum.{i,x,y}} {W : Set D.I}
  {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {K' : Type v} [Field K'] {G' : GroupScheme (Spec (CommRingCat.of K'))}
  [IsAffineHom G'.X.hom] {q : SplitPinning G'}
  (L : LeviCoordinates p D W) (L' : LeviCoordinates q D W)

/-- Match roots and characters with the same labels in the ambient datum. -/
def datumEquiv : RootPairing.Equiv p.rootDatum q.rootDatum where
  weightMap := L.weight.symm.trans L'.weight
  coweightMap := q.rootDatum.flip.toPerfPair.trans
    ((L.weight.symm.trans L'.weight).dualMap.trans p.rootDatum.flip.toPerfPair.symm)
  indexEquiv := L.index.trans L'.index.symm
  weight_coweight_transpose := by ext; simp
  root_weightMap := by
    ext j
    change L'.weight (L.weight.symm (p.rootDatum.root j)) =
      q.rootDatum.root (L'.index.symm (L.index j))
    rw [← L.root, LinearEquiv.symm_apply_apply, ← L'.root, Equiv.apply_symm_apply]
  coroot_coweightMap := by
    ext j
    simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq]
    ext χ
    obtain ⟨z, rfl⟩ := L.weight.surjective χ
    change q.rootDatum.toLinearMap (L'.weight (L.weight.symm (L.weight z)))
      (q.rootDatum.coroot j) = p.rootDatum.toLinearMap (L.weight z)
      (p.rootDatum.coroot (L.index.symm (L'.index j)))
    rw [LinearEquiv.symm_apply_apply, L'.pairing, L.pairing, Equiv.apply_symm_apply]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

theorem datumEquiv_weight (χ : D.X) :
    (L.datumEquiv L').weightEquiv (L.weight χ) = L'.weight χ :=
  congrArg L'.weight (L.weight.symm_apply_apply χ)

theorem datumEquiv_index (j : p.rootIndex) :
    L'.index ((L.datumEquiv L').indexEquiv j) = L.index j :=
  L'.index.apply_symm_apply _

theorem datumEquiv_simple {w : Facet.Words W}
    (b : w.base ≃ p.base.support) (b' : w.base ≃ q.base.support)
    (h : ∀ a, L.index (b a).val = a.val) (h' : ∀ a, L'.index (b' a).val = a.val)
    (a : w.base) :
    (L.datumEquiv L').indexEquiv (b a).val = (b' a).val := by
  apply L'.index.injective
  rw [datumEquiv_index, h, h']

/-- A common indexing of simple roots by the base of a system of words
makes the equivalence of root data based. -/
theorem datumEquiv_based {w : Facet.Words W}
    (b : w.base ≃ p.base.support) (b' : w.base ≃ q.base.support)
    (h : ∀ a, L.index (b a).val = a.val) (h' : ∀ a, L'.index (b' a).val = a.val)
    (j : p.rootIndex) :
    j ∈ p.base.support ↔ (L.datumEquiv L').indexEquiv j ∈ q.base.support := by
  constructor
  · intro hj
    obtain ⟨a, ha⟩ := b.surjective ⟨j, hj⟩
    rw [← show (b a).val = j from congrArg Subtype.val ha, datumEquiv_simple L L' b b' h h']
    exact (b' a).property
  · intro hj
    obtain ⟨a, ha⟩ := b'.surjective ⟨_, hj⟩
    have he : (b a).val = j := (L.datumEquiv L').indexEquiv.injective
      ((datumEquiv_simple L L' b b' h h' a).trans (congrArg Subtype.val ha))
    exact he ▸ (b a).property

section Lift

variable (p)

/-- Move the datum of the first pinning into a universe containing both fields. -/
def liftedDatum : RootDatum (ULift.{v} p.rootIndex)
    (ULift.{v} (characterLattice p.torus)) (ULift.{v} (cocharacterLattice p.torus)) :=
  p.rootDatum.map Equiv.ulift.symm ULift.moduleEquiv.symm ULift.moduleEquiv.symm

def toLifted : RootPairing.Equiv p.rootDatum (liftedDatum.{u,v} p) :=
  LocalModel.mapEquiv p.rootDatum Equiv.ulift.symm ULift.moduleEquiv.symm ULift.moduleEquiv.symm

theorem toLifted_based (j : p.rootIndex) :
    j ∈ p.base.support ↔ (toLifted.{u,v} p).indexEquiv j ∈
      (p.base.map (toLifted.{u,v} p)).support := by
  classical
  rw [RootPairing.Base.support_map_eq]
  simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]

/-- A single choice of integral divided powers in the common universe. -/
def liftedData : ChevalleyLieData (liftedDatum.{u,v} p) (p.base.map (toLifted.{u,v} p)) := by
  letI : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv L.weight
  letI : Module.Finite ℤ (ULift.{v} (characterLattice p.torus)) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  letI : p.rootDatum.IsReduced := p.isReduced
  letI : (liftedDatum.{u,v} p).IsReduced :=
    LocalModel.isReduced_map p.rootDatum _ _ _
  exact Classical.choice (nonempty_chevalleyLieData _ _)

end Lift

/-- A representation on the larger copy of the first datum, with the second
base corresponding to the first under the coordinate identification. -/
structure CommonChevalley where
  based : ∀ j, j ∈ q.base.support ↔ (L'.datumEquiv L).indexEquiv j ∈ p.base.support
  data : ChevalleyLieData (liftedDatum.{u,v} p) (p.base.map (toLifted.{u,v} p))

theorem nonempty_commonChevalley {w : Facet.Words W}
    (b : w.base ≃ p.base.support) (b' : w.base ≃ q.base.support)
    (h : ∀ a, L.index (b a).val = a.val) (h' : ∀ a, L'.index (b' a).val = a.val) :
    Nonempty (L.CommonChevalley L') :=
  ⟨⟨L'.datumEquiv_based L b' b h' h, liftedData p L⟩⟩

namespace CommonChevalley

variable {L L'} (A : L.CommonChevalley L')

/-- The first realization of the integral matrices. -/
def left : ChevalleyData p.rootDatum p.base :=
  (A.data.restrictAlong (toLifted.{u,v} p) (toLifted_based p)).toChevalleyData

/-- The second realization of the same matrices. -/
def right : ChevalleyData q.rootDatum q.base :=
  (A.data.restrictAlong (RootPairing.Equiv.comp (toLifted.{u,v} p) (L'.datumEquiv L))
    (fun j => (A.based j).trans (toLifted_based p _))).toChevalleyData

theorem wt_eq (a : Fin A.data.n) :
    L'.weight.symm (A.right.wt a) = L.weight.symm (A.left.wt a) := by
  apply L.weight.injective
  rw [LinearEquiv.apply_symm_apply]
  apply (toLifted.{u,v} p).weightEquiv.injective
  let e := (toLifted.{u,v} p).comp (L'.datumEquiv L)
  change e.weightEquiv (e.weightEquiv.symm (A.data.wt a)) =
    (toLifted.{u,v} p).weightEquiv ((toLifted.{u,v} p).weightEquiv.symm (A.data.wt a))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem e_eq {j : p.rootIndex} {j' : q.rootIndex} (hj : L.index j = L'.index j') :
    A.left.e j = A.right.e j' := by
  have h : (L'.datumEquiv L).indexEquiv j' = j :=
    L.index.injective ((L'.datumEquiv_index L j').trans hj.symm)
  change A.data.e ((toLifted.{u,v} p).indexEquiv j) =
    A.data.e ((toLifted.{u,v} p).indexEquiv ((L'.datumEquiv L).indexEquiv j'))
  rw [h]

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

theorem map_x (f : R →+* S) {j : p.rootIndex} {j' : q.rootIndex}
    (hj : L.index j = L'.index j') (s : R) :
    GeneralLinearGroup.map f (A.left.x j s) = A.right.x j' (f s) := by
  apply Units.ext
  change (divExp (A.left.e j) s).map f = divExp (A.right.e j') (f s)
  rw [divExp_map, A.e_eq hj]

theorem map_torusHom (f : R →+* S)
    (t : Multiplicative (characterLattice p.torus) →* Rˣ)
    (t' : Multiplicative (characterLattice q.torus) →* Sˣ)
    (ht : ∀ χ, f (t (Multiplicative.ofAdd (L.weight χ))) =
      (t' (Multiplicative.ofAdd (L'.weight χ)) : S)) :
    GeneralLinearGroup.map f (A.left.torusHom t) = A.right.torusHom t' := by
  apply Units.ext
  change (A.left.torusHom t).val.map f = (A.right.torusHom t').val
  rw [ChevalleyData.coe_torusHom, ChevalleyData.coe_torusHom, diagonal_map (map_zero _)]
  apply congrArg diagonal
  funext a
  have h := ht (L.weight.symm (A.left.wt a))
  rw [LinearEquiv.apply_symm_apply, ← A.wt_eq, LinearEquiv.apply_symm_apply] at h
  exact h

theorem map_eF {F : Type u} [Field F] {F' : Type v} [Field F'] (f : F →+* F')
    {j : p.rootIndex} {j' : q.rootIndex} (hj : L.index j = L'.index j') :
    (A.left.eF (F := F) j).map f = A.right.eF (F := F') j' := by
  unfold ChevalleyData.eF
  rw [A.e_eq hj]
  ext a b
  simp

theorem map_torusSub (f : R ≃+* S) :
    (A.left.torusSub R).map (GeneralLinearGroup.map f.toRingHom) = A.right.torusSub S := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    let e := (L'.weight.symm.trans L.weight).toAddEquiv.toMultiplicative
    let t' := (Units.map f.toRingHom.toMonoidHom).comp (t.comp e.toMonoidHom)
    refine ⟨t', (A.map_torusHom f.toRingHom t t' ?_).symm⟩
    intro χ
    change f (t (Multiplicative.ofAdd (L.weight χ))) =
      f (t (Multiplicative.ofAdd (L.weight (L'.weight.symm (L'.weight χ)))))
    rw [LinearEquiv.symm_apply_apply]
  · rintro _ ⟨t', rfl⟩
    let e := (L.weight.symm.trans L'.weight).toAddEquiv.toMultiplicative
    let t := (Units.map f.symm.toRingHom.toMonoidHom).comp (t'.comp e.toMonoidHom)
    refine ⟨_, ChevalleyData.torusHom_mem_torusSub t, A.map_torusHom f.toRingHom t t' ?_⟩
    intro χ
    change f (f.symm (t' (Multiplicative.ofAdd (L'.weight (L.weight.symm (L.weight χ)))))) =
      (t' (Multiplicative.ofAdd (L'.weight χ)) : S)
    rw [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

theorem map_allRoots (f : R ≃+* S) :
    (A.left.rootsSub R Set.univ).map (GeneralLinearGroup.map f.toRingHom) =
      A.right.rootsSub S Set.univ := by
  rw [ChevalleyData.rootsSub, ChevalleyData.rootsSub, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  apply Set.Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hg
    obtain ⟨s, rfl⟩ := ChevalleyData.mem_rootSub.mp hj
    obtain ⟨j', hj'⟩ := L'.index.surjective (L.index j)
    rw [A.map_x f.toRingHom hj'.symm]
    exact Set.mem_iUnion₂.mpr ⟨j', Set.mem_univ _, ChevalleyData.x_mem_rootSub _ _⟩
  · intro g hg
    obtain ⟨j', _, hj'⟩ := Set.mem_iUnion₂.mp hg
    obtain ⟨s', rfl⟩ := ChevalleyData.mem_rootSub.mp hj'
    obtain ⟨j, hj⟩ := L.index.surjective (L'.index j')
    obtain ⟨s, rfl⟩ := f.surjective s'
    exact ⟨_, Set.mem_iUnion₂.mpr ⟨j, Set.mem_univ _, ChevalleyData.x_mem_rootSub _ _⟩,
      A.map_x f.toRingHom hj s⟩

theorem map_chevSub (f : R ≃+* S) :
    (A.left.chevSub R).map (GeneralLinearGroup.map f.toRingHom) = A.right.chevSub S := by
  rw [ChevalleyData.chevSub, ChevalleyData.chevSub, Subgroup.map_sup,
    A.map_torusSub f, A.map_allRoots f]

/-- Entrywise comparison of the subgroups generated by the torus and root elements. -/
def groupEquiv (f : R ≃+* S) : A.left.chevSub R ≃* A.right.chevSub S :=
  ((A.left.chevSub R).equivMapOfInjective (GeneralLinearGroup.map f.toRingHom)
    (glMapEquiv f).injective).trans (MulEquiv.subgroupCongr (A.map_chevSub f))

theorem groupEquiv_apply (f : R ≃+* S) (g : A.left.chevSub R) :
    (A.groupEquiv f g).val = GeneralLinearGroup.map f.toRingHom g.val := rfl

end CommonChevalley

end Langlands.Endoscopy.Weighted.LeviCoordinates

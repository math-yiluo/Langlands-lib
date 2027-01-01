import Langlands.Ngo.Hitchin.LatticeReduction
import Langlands.Ngo.Counting.FullRankRefinementProof
import Langlands.AlgebraicGeometry.SmoothReducedBase

/-! # Refining a lattice into the kernel of framed gluing over a finite field -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)
variable {G Q E : CommGroupScheme (Spec (CommRingCat.of k))}
  {X Y : Over (Spec (CommRingCat.of k))} (D : LatticeReduction G Q X Y) (f : G.toGrp ⟶ E.toGrp)

/-- Simultaneous finite étale refinement using exactly the lattice points
killed by gluing. The refined space is a torsor under the kernel of the
comparison of groups. -/
structure GluingRefinement where
  group : CommGroupScheme (Spec (CommRingCat.of k))
  space : Over (Spec (CommRingCat.of k))
  fine : LatticeReduction G group X space
  sameAction : fine.action = D.action
  points : fine.lattice.points = D.lattice.points ⊓ (geometricHom k G E f).ker
  index : (fine.lattice.points.subgroupOf D.lattice.points).FiniteIndex
  killed : fine.lattice.incl.hom.hom ≫ f.hom.hom = 1
  groupMap : group.toGrp ⟶ Q.toGrp
  spaceMap : space ⟶ Y
  project_map : fine.project ≫ groupMap = D.project
  reduce_map : fine.reduce ≫ spaceMap = D.reduce
  finiteGroup : IsFinite groupMap.hom.hom.left
  etaleGroup : Etale groupMap.hom.hom.left
  surjectiveGroup : Surjective groupMap.hom.hom.left
  finiteSpace : IsFinite spaceMap.left
  torsor : IsKernelTorsor fine.residualAction groupMap spaceMap
  equivariant : IsActionMap fine.residualAction D.residualAction groupMap spaceMap

namespace GluingRefinement

variable {D f} (R : D.GluingRefinement f)

/-- The homomorphism on the refined quotient, with values in the framed group. -/
def gluing : R.group.toGrp ⟶ E.toGrp := R.fine.glue f R.killed

theorem project_gluing : R.fine.project.hom.hom ≫ R.gluing.hom.hom = f.hom.hom :=
  R.fine.project_glue f R.killed

theorem proper [IsProper Y.hom] : IsProper R.space.hom := by
  have := R.finiteSpace
  rw [← Over.w R.spaceMap]
  infer_instance

theorem reduced [IsReduced Y.left] : IsReduced R.space.left := by
  have := R.torsor.1
  exact Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced R.spaceMap.left

theorem affine [IsAffineHom Q.X.hom] : IsAffineHom R.group.X.hom := by
  have := R.finiteGroup
  rw [← Over.w R.groupMap.hom.hom]
  infer_instance

theorem smooth [Smooth Q.X.hom] : Smooth R.group.X.hom := by
  have := R.etaleGroup
  rw [← Over.w R.groupMap.hom.hom]
  infer_instance

end GluingRefinement

open private frobenius_points from Langlands.Ngo.Counting.LatticeGroupProof
open private trivialOfPoints from Langlands.Ngo.Counting.LatticeTransitionGeometry
open private descend from Langlands.Ngo.Counting.LatticeActionProof

variable [Finite k]

private theorem stable_intersection :
    (D.lattice.points ⊓ (geometricHom k G E f).ker).map
      (geometricFrobeniusOnPoints k G.toGrp).toMonoidHom =
        D.lattice.points ⊓ (geometricHom k G E f).ker := by
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ := geometricFrobeniusOnPoints k E.toGrp
  let h := geometricHom k G E f
  have comm (x) : h (σ x) = τ (h x) :=
    Category.assoc (ringTestMap k (FiniteField.geometricFrobenius k
      (AlgebraicClosure k)).toAlgHom) x f.hom.hom
  have stable : D.lattice.points.map σ.toMonoidHom = D.lattice.points :=
    frobenius_points D.lattice
  apply le_antisymm
  · rintro _ ⟨x, ⟨hx, hfx⟩, rfl⟩
    refine ⟨stable.le ⟨x, hx, rfl⟩, ?_⟩
    change h (σ x) = 1
    rw [comm, show h x = 1 from hfx, map_one]
  · rintro y ⟨hy, hfy⟩
    obtain ⟨x, hx, rfl⟩ := stable.ge hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    change h x = 1
    apply τ.injective
    rw [← comm, map_one]
    exact hfy

variable [LocallyOfFiniteType E.X.hom] [QuasiCompact E.X.hom]

private theorem finite_order (z : geometricPoints k E) : IsOfFinOrder z := by
  have : Finite (componentGroup k E) := (pointComponents k E).2.1 inferInstance
  obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite (componentProjection k E z)).exists_pow_eq_one
  have ht := (neutralPoint k E).2.2.1 (z ^ n) (by rw [map_pow, h])
  exact (isOfFinOrder_pow.mp ht).resolve_right hn.ne'

variable [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
  [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]

/-- Refine the simultaneous quotients so that any given homomorphism to a
finite-type commutative group scheme descends through the refined group. -/
def refineGluing (hc : HasQuasiCompactGeometricStabilizers k G D.action) :
    D.GluingRefinement f := by
  apply Classical.choice
  let A := D.lattice.points ⊓ (geometricHom k G E f).ker
  have hp (g) (hg : g ∈ D.lattice.points) : ∃ n : ℕ, 0 < n ∧ g ^ n ∈ A := by
    obtain ⟨n, hn, he⟩ := (finite_order (geometricHom k G E f g)).exists_pow_eq_one
    exact ⟨n, hn, D.lattice.points.pow_mem hg n, by
      change geometricHom k G E f (g ^ n) = 1
      rw [map_pow, he]⟩
  obtain ⟨L, hL, hidx, Q', q', j, Y', r', v, b, _, _, hq, hj, hjf, hje, hjs,
      _, _, hr, hv, hvf, _, hb, ht, he⟩ :=
    fullRankRefinement k G Q D.lattice D.project D.groupQuotient X Y D.action D.reduce
      hc D.orbitQuotient A inf_le_left (D.stable_intersection f) hp
  let D' : LatticeReduction G Q' X Y' := ⟨L, q', hq, D.action, r', hr⟩
  have hk : L.incl.hom.hom ≫ f.hom.hom = 1 := by
    have := L.étale
    apply trivialOfPoints (L.incl ≫ f)
    intro x
    change x ≫ L.incl.hom.hom ≫ f.hom.hom = 1
    rw [← Category.assoc]
    have hm : x ≫ L.incl.hom.hom ∈ A := hL.le ⟨x, rfl⟩
    exact hm.2
  have hbe : b = D'.residualAction := (descend hq hr).choose_spec.2 b hb
  subst b
  exact ⟨⟨Q', Y', D', rfl, hL, hidx, hk, j, v, hj, hv, hjf, hje, hjs, hvf, ht,
    he D.residualAction (fun _ => D.reduce_act)⟩⟩

end Langlands.Ngo.Hitchin.DiscProduct.LatticeReduction

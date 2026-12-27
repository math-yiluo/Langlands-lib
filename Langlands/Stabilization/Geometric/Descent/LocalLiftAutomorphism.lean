import Langlands.Stabilization.Geometric.Descent.LocalDescendant
import Langlands.Stabilization.Geometric.Descent.PolynomialPowers
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Local lift conjugation on descendant points -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Topology
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.LocalDescendant

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    (d : LocalDescendant q x k) (l : localLifts q x)

theorem map_closed (v : S) : IsClosedSubgroup (d.map v) := by
  let i := descendantι ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive (x v)
    ((q.localExtension v.val).map (j v))
  have hi : IsClosedSubgroup i := descendantι_closed _ _ _
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have h := IsClosedSubgroup.iso_comp ((d.represents v).isoOfIsRepresentedBy hrep) hi
  rwa [(d.represents v).isoOfIsRepresentedBy_hom_comp] at h

/-- Conjugation by a lift on the component of the descendant. -/
def liftAut : MulAut (H.ComponentPoints S k) :=
  (d.pointsEquiv.trans (localLiftConjugation q x l)).trans d.pointsEquiv.symm

theorem inclusion_liftAut (a : H.ComponentPoints S k) :
    d.inclusion (d.liftAut l a) = MulAut.conj l.val (d.inclusion a) :=
  d.inclusion_conjugate l a

theorem liftAut_unipotent (a : H.ComponentPoints S k) (v : S)
    (ha : ((H.localGroup v.val).component (k v)).Unipotent (a v)) :
    ((H.localGroup v.val).component (k v)).Unipotent (d.liftAut l a v) := by
  have hu := (ha.map (D := (G.localGroup v.val).component (j v)) (d.map v)).conj (l.val v)
  have he : rationalPoints.map (d.map v) (d.liftAut l a v) =
      MulAut.conj (l.val v) (rationalPoints.map (d.map v) (a v)) :=
    congrFun (d.inclusion_liftAut l a) v
  rw [← he] at hu
  exact (PolynomialPowers.of_map (d.map v) (d.map_closed v) hu).unipotent

attribute [local instance] Component.pointTopology

theorem map_isClosedEmbedding (v : S) : IsClosedEmbedding (rationalPoints.map (d.map v)) := by
  let C := (H.localGroup v.val).component (k v)
  let D := (G.localGroup v.val).component (j v)
  let := C.reductive.isAffineHom
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := isAffine_of_isAffineHom D.G.X.hom
  have : IsClosedImmersion (d.map v).hom.hom.left := d.map_closed v
  exact isClosedEmbedding_rationalPointMap (AtPlace F v.val) (d.map v).hom.hom

theorem liftAut_continuous : Continuous (d.liftAut l) := by
  apply continuous_pi
  intro v
  let := ((G.localGroup v.val).component (j v)).isTopologicalGroup_points
  apply (d.map_isClosedEmbedding v).isInducing.continuous_iff.mpr
  have he : (rationalPoints.map (d.map v)) ∘ (fun a => d.liftAut l a v) =
      fun a : H.ComponentPoints S k => MulAut.conj (l.val v) (d.inclusion a v) := by
    funext a
    exact congrFun (d.inclusion_liftAut l a) v
  rw [he]
  exact (continuous_const.mul ((d.map_isClosedEmbedding v).continuous.comp
    (continuous_apply v))).mul_const _

end Langlands.Stabilization.Geometric.Descent.LocalDescendant

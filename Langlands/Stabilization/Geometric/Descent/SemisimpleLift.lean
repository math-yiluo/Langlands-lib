import Langlands.Stabilization.Geometric.Descent.CocharacterLift
import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.GroupScheme.Torus.InducedCompositum
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # Semisimplicity of lifts through an induced central extension -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.GaloisPointComparison Descent
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [CharZero F]

namespace Descent.CentralQuotient

variable {Z : CommGroupScheme (Spec (CommRingCat.of F))}

omit [CharZero F] in
theorem geometric {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} (h : CentralQuotient i q) :
    CentralQuotient (Z := (CommGroupScheme.baseChange (baseMap F (AlgebraicClosure F))).obj Z)
      ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map i)
      ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).map q) := by
  let K := AlgebraicClosure F
  refine ⟨?_, h.closed.baseChange _, h.central.baseChange _, ?_,
    connectedReductiveFieldExtensionStatement F K G h.source,
    connectedReductiveFieldExtensionStatement F K Q h.target⟩
  · obtain ⟨L, hL, aL, hfin, hgal, hs, _⟩ := h.induced
    let e : L →ₐ[F] K := IsAlgClosed.lift
    let : Algebra L K := e.toRingHom.toAlgebra
    have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
    exact IsInducedTorus.baseChange_of_common_splitting (K := K) (M := K) (L := L) h.induced hs
  · have hq := h.quotient.baseChange (baseMap F K)
    rw [← SubgroupFunctor.range_baseChangeHom] at hq
    exact hq

variable {C D : Component F} {i : Z.toGrp ⟶ C.G} {q : C.G ⟶ D.G}

theorem semisimple_of_map (h : CentralQuotient i q) (x : C.points)
    (hx : D.Semisimple (rationalPoints.map q x)) : C.Semisimple x := by
  let K := AlgebraicClosure F
  let p := (GroupScheme.baseChange (baseMap F K)).map q
  obtain ⟨T, j, hT, hj, t, ht⟩ := D.inGeometricTorus_of_semisimple hx
  let H := h.geometric.preimageTorus j hT hj
  let a : H.toGrp ⟶ baseChanged F K C.G := SubgroupPreimage.inclusion p j
  apply C.semisimple_of_inGeometricTorus
  refine ⟨H, a, h.geometric.preimage_isTorus j hT hj, SubgroupPreimage.isClosedSubgroup p j hj, ?_⟩
  let y := geometricRationalPointHom (K := K) C.G x
  have hm : y ∈ (SubgroupFunctor.range a).carrier (Over.mk (𝟙 _)) := by
    rw [SubgroupPreimage.range_inclusion, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨t, ?_⟩
    rw [rationalPoints.map_apply, geometricRationalPointHom_apply, rationalPoints.map_apply] at ht
    unfold y
    rw [geometricRationalPointHom_apply]
    exact ht.trans (geometricRationalPoint_natural (K := K) q.hom.hom x).symm
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hm
  exact ⟨z, hz⟩

theorem semisimple_map_iff (h : CentralQuotient i q) (x : C.points) :
    D.Semisimple (rationalPoints.map q x) ↔ C.Semisimple x :=
  ⟨h.semisimple_of_map x, fun hx => hx.map q⟩

end Descent.CentralQuotient

namespace CentralExtension

variable {G Q : MultipleGroup F} (q : CentralExtension G Q) (i : G.Index)

theorem semisimple_map_iff (x : (G.component i).points) :
    (Q.component (q.index i)).Semisimple (rationalPoints.map (q.map i) x) ↔
      (G.component i).Semisimple x :=
  (q.componentQuotient i).semisimple_map_iff x

/-- A section on rational semisimple classes, with no conditions at the places. -/
def liftSS (c : RationalSS (Q.component (q.index i))) : RationalSS (G.component i) :=
  let h := (q.componentQuotient i).surjective c.rep
  RationalSS.ofPoint h.choose ((q.semisimple_map_iff i _).mp (h.choose_spec.symm ▸ c.semisimple))

@[simp] theorem map_liftSS (c : RationalSS (Q.component (q.index i))) :
    RationalSS.map (D := Q.component (q.index i)) (q.map i) (q.liftSS i c) = c := by
  let h := (q.componentQuotient i).surjective c.rep
  apply Subtype.ext
  change ConjClasses.mk (rationalPoints.map (q.map i) h.choose) = c.val
  rw [h.choose_spec, RationalSS.mk_rep]

end CentralExtension

end Langlands.Stabilization.Geometric

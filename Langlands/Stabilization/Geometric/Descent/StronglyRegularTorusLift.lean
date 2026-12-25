import Langlands.Stabilization.Geometric.Descent.SemisimpleLift
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.PointCentralizer

/-! # Centralizers of torus points and their lifts through central quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme

/-- If the full centralizer of a point of a maximal torus is a torus, then the centralizer of
the point is contained in the maximal torus on every test scheme. -/
theorem pointCentralizer_le_range_of_isTorus {k : Type u} [Field k]
    {Q : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hQ : IsConnectedReductive Q) (i : T.toGrp ⟶ Q) (hi : IsMaximalTorus i)
    (t : rationalPoints T.toGrp)
    (h : IsTorus (fullCentralizer hQ (rationalPoints.map i t)).group) :
    Q.pointCentralizer (rationalPoints.map i t) ≤ SubgroupFunctor.range i := by
  let C := fullCentralizer hQ (rationalPoints.map i t)
  have : IsCommMonObj C.group.X := h.isCommMonObj
  rw [← maximalTorusCentralizer k Q hQ T i hi]
  intro U c hc
  rw [← C.represents.2] at hc
  obtain ⟨c', rfl⟩ := SubgroupFunctor.mem_range.mp hc
  intro V a s
  have hs : s ≫ i.hom.hom ∈ (Q.pointCentralizer (rationalPoints.map i t)).carrier V := by
    rw [mem_pointCentralizer, rationalPoints.map_apply, ← Category.assoc,
      ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  rw [← C.represents.2] at hs
  obtain ⟨s', hs'⟩ := SubgroupFunctor.mem_range.mp hs
  rw [← hs']
  change (a ≫ c' ≫ C.hom.hom.hom) * (s' ≫ C.hom.hom.hom) =
    (s' ≫ C.hom.hom.hom) * (a ≫ c' ≫ C.hom.hom.hom)
  rw [← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- The base change of a section is the inverse base-point comparison of its pullback. -/
theorem baseChangeSectionHom_eq_symm {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    baseChangeSectionHom b G x = (baseChangeBasePointsEquiv b G).symm (toUnit (Over.mk b) ≫ x) := by
  let r : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (by simp)
  change (baseChangeBasePointsEquiv b G).symm (r ≫ x) = _
  rw [toUnit_unique r (toUnit _)]

/-- A containment of the centralizer of a section in a subgroup persists after base change:
a point over the new base commuting with the base-changed section lies in the base-changed
subgroup. -/
theorem mem_range_baseChange_of_commute {S S' : Scheme.{u}} (b : S' ⟶ S) {G H : GroupScheme S}
    (x : Over.mk (𝟙 S) ⟶ G.X) (j : H ⟶ G) (h : G.pointCentralizer x ≤ SubgroupFunctor.range j)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj G).X)
    (hg : Commute g (baseChangeSectionHom b G x)) :
    g ∈ (SubgroupFunctor.range ((GroupScheme.baseChange b).map j)).carrier (Over.mk (𝟙 S')) := by
  have h1 : g ∈ ((G.pointCentralizer x).baseChange b).carrier (Over.mk (𝟙 S')) := by
    rw [pointCentralizer_baseChange, mem_pointCentralizer,
      toUnit_unique (toUnit (Over.mk (𝟙 S'))) (𝟙 (Over.mk (𝟙 S'))), Category.id_comp,
      ← baseChangeSectionHom_eq_symm]
    exact hg
  rw [SubgroupFunctor.range_baseChangeHom]
  exact SubgroupFunctor.baseChange_mono b h _ h1

variable {k : Type u} [Field k] [CharZero k]

/-- Let `q : C → D` be a central quotient by an induced torus and `ψ : D ≅ G'`. If the
centralizer of the image of a point `y` of `C` in `G'` is contained in a closed torus `T` of
`G'`, then the full centralizer of `y` is a torus: it is the preimage of `T`. -/
theorem isTorus_fullCentralizer_of_centralQuotient
    {C D : Component k} {Z : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : Z.toGrp ⟶ C.G} {q : C.G ⟶ D.G} (h : CentralQuotient i q)
    {G' : GroupScheme (Spec (CommRingCat.of k))} (ψ : D.G ≅ G')
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G')
    (hT : IsTorus T.toGrp) (hj : IsClosedSubgroup j) (y : C.points)
    (hc : G'.pointCentralizer (rationalPoints.map (q ≫ ψ.hom) y) ≤ SubgroupFunctor.range j) :
    IsTorus (fullCentralizer C.reductive y).group := by
  let j' : T.toGrp ⟶ D.G := j ≫ ψ.inv
  have hj' : IsClosedSubgroup j' := by
    have : IsClosedImmersion j.hom.hom.left := hj
    have : IsClosedImmersion ψ.inv.hom.hom.left := IsClosedSubgroup.of_iso ψ.symm
    show IsClosedImmersion (j.hom.hom.left ≫ ψ.inv.hom.hom.left)
    infer_instance
  let P := SubgroupPreimage.groupScheme q j'
  let a := SubgroupPreimage.inclusion q j'
  have hP : IsTorus P := h.preimage_isTorus j' hT hj'
  have : IsCommMonObj P.X := hP.isCommMonObj
  have hle : C.G.pointCentralizer y ≤ SubgroupFunctor.range a := by
    intro U c hc'
    rw [SubgroupPreimage.range_inclusion, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    have hp : c ≫ (q ≫ ψ.hom).hom.hom ∈
        (G'.pointCentralizer (rationalPoints.map (q ≫ ψ.hom) y)).carrier U := by
      rw [mem_pointCentralizer] at hc' ⊢
      rw [rationalPoints.map_apply, ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, hc']
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (hc U hp)
    refine ⟨w, ?_⟩
    have hw' : w ≫ j.hom.hom ≫ ψ.inv.hom.hom = c ≫ q.hom.hom := by
      rw [← Category.assoc, hw, Grp.comp_hom_hom, Category.assoc, Category.assoc,
        ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    exact hw'
  have hrep : (C.G.pointCentralizer y).IsRepresentedBy a :=
    ⟨(SubgroupPreimage.isClosedSubgroup q j' hj').mono_overHom,
      range_eq_pointCentralizer C.G y hle⟩
  exact IsTorus.of_iso ((fullCentralizer C.reductive y).represents.isoOfIsRepresentedBy hrep) hP

end Langlands.Stabilization.Geometric.Descent

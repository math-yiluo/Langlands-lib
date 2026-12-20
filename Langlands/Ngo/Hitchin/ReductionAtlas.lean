import Langlands.Ngo.Hitchin.ChartRelations
import Langlands.Ngo.Hitchin.NeutralReduction

/-! # Exactness on components from an atlas carrying reductions -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {J K : CommGroupScheme X.left} (i : J ⟶ K)

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A smooth chart of the target stack on which its family of torsors lifts
through the given homomorphism. -/
structure ReductionAtlas where
  atlas : FamilyAtlas (picardIsoClasses X K)
  lft : LocallyOfFiniteType atlas.chart.hom
  source : Bun X J.toGrp atlas.chart
  target : Bun X K.toGrp atlas.chart
  along : Along ((GroupScheme.baseChange (family X atlas.chart).hom).map
    (CommGroupScheme.groupHom i)) source target
  obj : atlas.obj = classOf (F := bunStack X K.toGrp)
    ((bunStackEquivalence X K.toGrp atlas.chart).functor.obj target)

namespace ReductionAtlas

attribute [local instance] lft

variable {X i} (A : ReductionAtlas X i)

abbrev liftAt (s : pt ⟶ A.atlas.chart) := (picardFiber X J s).obj A.source
abbrev targetAt (s : pt ⟶ A.atlas.chart) := (picardFiber X K s).obj A.target

theorem point (s : pt ⟶ A.atlas.chart) :
    picardPointClass X K (A.targetAt s) = (picardIsoClasses X K).map s.op A.atlas.obj := by
  rw [A.obj]
  exact picardPointClass_fiber X K s A.target

private theorem iso_of_point_eq {Q R : FppfTorsor K.toGrp}
    (h : picardPointClass X K Q = picardPointClass X K R) : Nonempty (Q ≅ R) := by
  let E := picardPointEquivalence X K
  obtain ⟨e⟩ := (classOf_eq_iff (F := bunStack X K.toGrp) (E.inverse.obj Q) (E.inverse.obj R)).mp h
  exact ⟨(E.counitIso.app Q).symm ≪≫ E.functor.mapIso e ≪≫ E.counitIso.app R⟩

private def post {P : FppfTorsor J.toGrp} {Q R : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P Q) (g : Q ⟶ R) :
    Along (CommGroupScheme.groupHom i) P R where
  hom := a.hom ≫ g.iso.hom
  equivariant h p := by rw [← Category.assoc, a.equivariant, g.equivariant, Category.assoc]

def extension (s : pt ⟶ A.atlas.chart) :
    Along (CommGroupScheme.groupHom i) (A.liftAt s) (A.targetAt s) :=
  picardFiberAlong X i s A.along

theorem lift [IsAlgClosed k] (Q : FppfTorsor K.toGrp) :
    ∃ s : pt ⟶ A.atlas.chart, picardPointClass X K Q = (picardIsoClasses X K).map s.op A.atlas.obj ∧
      Nonempty (Along (CommGroupScheme.groupHom i) (A.liftAt s) Q) := by
  obtain ⟨s, hs⟩ := A.atlas.rational_surjective (picardPointClass X K Q)
  obtain ⟨e⟩ := iso_of_point_eq ((A.point s).trans hs)
  exact ⟨s, hs.symm, ⟨post (A.extension s) e.hom⟩⟩

variable [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]

private def opposite {P : FppfTorsor J.toGrp} {Q : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P Q) :
    Along (CommGroupScheme.groupHom i) P.oppositeTorsor Q.oppositeTorsor where
  hom := a.hom
  equivariant h p := by
    change (letI := P.inverseAction; h • p) ≫ a.hom =
      (letI := Q.inverseAction; (h ≫ (CommGroupScheme.groupHom i).hom.hom) • (p ≫ a.hom))
    rw [P.inverseAction_smul, Q.inverseAction_smul, a.equivariant, GrpObj.inv_comp]

private theorem difference {P R : FppfTorsor J.toGrp} {Q : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P Q) (b : Along (CommGroupScheme.groupHom i) R Q) :
    picardClass X J P - picardClass X J R ∈ reductionClasses X i (FppfTorsor.trivial K.toGrp) := by
  let D := picardProduct X J R.oppositeTorsor P
  let E := picardProduct X K Q.oppositeTorsor Q
  obtain ⟨c, _⟩ := (opposite b).exists_product a D E
  refine ⟨D.Q, ⟨post c E.cancelHom⟩, ?_⟩
  rw [picardClass_product, picardClass_opposite, sub_eq_add_neg, add_comm]

/-- Classes containing an actual reduction of the trivial torsor. -/
def trivialReductions (X : Over (Spec (.of k))) {J K : CommGroupScheme X.left} (i : J ⟶ K)
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom] :
    AddSubgroup (picardComponents X J) := by
  let S := reductionClasses X i (FppfTorsor.trivial K.toGrp)
  have h0 : (0 : picardComponents X J) ∈ S := by
    let φ := CommGroupScheme.groupHom i
    exact ⟨FppfTorsor.trivial J.toGrp, ⟨⟨φ.hom.hom, fun h p => MonObj.mul_comp h p φ.hom.hom⟩⟩, rfl⟩
  have hd : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S := by
    rintro _ ⟨P, ⟨a⟩, rfl⟩ _ ⟨R, ⟨b⟩, rfl⟩
    exact difference a b
  have hn : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa only [zero_sub] using hd _ h0 _ hx
  exact ⟨⟨⟨S, fun {x y} hx hy => by simpa only [sub_neg_eq_add] using hd _ hx _ (hn _ hy)⟩,
    h0⟩, fun {_} => hn _⟩

variable [IsAlgClosed k]

include A in
theorem surjective : Function.Surjective (picardComponentsMap X i) := by
  apply picardComponentsMap_surjective
  intro Q
  obtain ⟨s, _, hs⟩ := A.lift Q
  exact ⟨_, hs⟩

omit [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom] in
private theorem same_component (s t : pt ⟶ A.atlas.chart)
    (h : Langlands.AlgebraicGeometry.ComponentConstant.sectionComponent A.atlas.chart s =
      Langlands.AlgebraicGeometry.ComponentConstant.sectionComponent A.atlas.chart t) :
    picardClass X J (A.liftAt s) = picardClass X J (A.liftAt t) := by
  apply (picardFamilyEquiv X J).injective
  rw [picardFamilyEquiv_class, picardFamilyEquiv_class, liftAt, liftAt,
    picardPointClass_fiber, picardPointClass_fiber]
  exact familyClass_eq_of_component s t _ h

private theorem label_eq (s t : pt ⟶ A.atlas.chart) (h : A.atlas.RationalStep s t) :
    (QuotientAddGroup.mk' (trivialReductions X i)) (picardClass X J (A.liftAt s)) =
    (QuotientAddGroup.mk' (trivialReductions X i)) (picardClass X J (A.liftAt t)) := by
  rcases h with hc | he
  · rw [A.same_component s t hc]
  obtain ⟨e⟩ := iso_of_point_eq ((A.point s).trans (he.trans (A.point t).symm))
  apply QuotientAddGroup.eq.mpr
  rw [add_comm, ← sub_eq_add_neg]
  exact difference (A.extension t) (post (A.extension s) e.hom)

include A in
/-- If a chart carries a lift, every class mapping to the identity component
has a representative extending to the trivial torsor. -/
theorem ker_eq : (picardComponentsMap X i).ker = trivialReductions X i := by
  let q := QuotientAddGroup.mk' (trivialReductions X i)
  ext x
  constructor
  · intro hx
    obtain ⟨P, rfl⟩ := picardClass_surjective X J x
    obtain ⟨Q, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
    obtain ⟨s, hs, ⟨bs⟩⟩ := A.lift Q
    obtain ⟨t, ht, ⟨bt⟩⟩ := A.lift (FppfTorsor.trivial K.toGrp)
    have he : picardClass X K Q = picardClass X K (FppfTorsor.trivial K.toGrp) :=
      (picardComponentsMap_class X i a).symm.trans (AddMonoidHom.mem_ker.mp hx)
    have hf := congrArg (picardFamilyEquiv X K) he
    rw [picardFamilyEquiv_class, picardFamilyEquiv_class, hs, ht] at hf
    have hl : q (picardClass X J (A.liftAt s)) = q (picardClass X J (A.liftAt t)) :=
      A.atlas.eq_of_familyClass_eq _ A.label_eq s t hf
    have hp : q (picardClass X J P) = q (picardClass X J (A.liftAt s)) :=
      QuotientAddGroup.eq.mpr (by
        rw [add_comm, ← sub_eq_add_neg]
        exact difference bs a)
    exact (QuotientAddGroup.eq_zero_iff _).mp (hp.trans (hl.trans
      ((QuotientAddGroup.eq_zero_iff _).mpr (show picardClass X J (A.liftAt t) ∈
        trivialReductions X i from ⟨_, ⟨bt⟩, rfl⟩))))
  · rintro ⟨P, ⟨a⟩, rfl⟩
    exact picardComponentsMap_class X i a

end ReductionAtlas
end Langlands.Ngo.Hitchin

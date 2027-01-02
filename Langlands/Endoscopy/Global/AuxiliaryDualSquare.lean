import Langlands.Endoscopy.Global.AuxiliaryFibreProduct
import Langlands.GroupScheme.ZExtensionQuasiSplitProof

/-! # The projections of the auxiliary fibre product as z-extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (z t u : ZExtension G) (p : u.H ⟶ z.H) (q : u.H ⟶ t.H)

/-- The kernel of the projection to `z.H` is the given kernel of `t.p`.
Using an arbitrary pullback square allows the same construction for both projections. -/
def projectionExtension (sq : IsPullback p q z.p t.p) : ZExtension z.H where
  H := u.H
  Z := t.Z
  p := p
  i := sq.lift 0 t.i (by rw [zero_comp, t.isZExtension.inclusion_comp])
  isZExtension := by
    let j := sq.lift 0 t.i (by rw [zero_comp, t.isZExtension.inclusion_comp])
    have hjp : j ≫ p = 0 := sq.lift_fst _ _ _
    have hjq : j ≫ q = t.i := sq.lift_snd _ _ _
    have hp : j.hom.hom ≫ p.hom.hom = 1 := congrArg (fun a => a.hom.hom) hjp
    have hq : j.hom.hom ≫ q.hom.hom = t.i.hom.hom := congrArg (fun a => a.hom.hom) hjq
    have pb : IsPullback p.hom.hom q.hom.hom z.p.hom.hom t.p.hom.hom :=
      sq.map (Grp.forget (Over _))
    have pb' : IsPullback p.hom.hom.left q.hom.hom.left z.p.hom.hom.left t.p.hom.hom.left :=
      pb.map (Over.forget _)
    refine ⟨t.isZExtension.induced, ?_, ?_, ?_, u.isZExtension.source_reductive,
      z.isZExtension.source_reductive, u.isZExtension.derived_simplyConnected⟩
    · have : IsSeparated (q.hom.hom.left ≫ t.H.X.hom) := by
        rw [Over.w q.hom.hom]
        exact fieldSeparated F u.H
      have : IsSeparated q.hom.hom.left := IsSeparated.of_comp _ t.H.X.hom
      have : IsClosedImmersion (j.hom.hom.left ≫ q.hom.hom.left) := by
        rw [show j.hom.hom.left ≫ q.hom.hom.left = t.i.hom.hom.left from
          congrArg (fun a => a.hom.hom.left) hjq]
        exact t.isZExtension.closed
      exact IsClosedImmersion.of_comp j.hom.hom.left q.hom.hom.left
    · change IsCentral j
      intro T x T' a w
      show _ * _ = _ * _
      apply pb.hom_ext
      · simp only [MonObj.mul_comp, Category.assoc, hp, MonObj.comp_one, one_mul, mul_one]
      · have hc := t.isZExtension.central T x T' a (w ≫ q.hom.hom)
        simpa only [MonObj.mul_comp, Category.assoc, hq] using hc.eq
    refine ⟨MorphismProperty.of_isPullback pb'.flip t.isZExtension.quotient.1,
      MorphismProperty.of_isPullback pb'.flip t.isZExtension.quotient.2.1,
      MorphismProperty.of_isPullback pb'.flip t.isZExtension.quotient.2.2.1, ?_⟩
    change SubgroupFunctor.range (kernelι p) = SubgroupFunctor.range j
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    rw [mem_range_kernelι_iff]
    constructor
    · intro hx
      have hxq : x ≫ q.hom.hom ∈ (SubgroupFunctor.range t.i).carrier T := by
        rw [← t.isZExtension.quotient.2.2.2, mem_range_kernelι_iff, Category.assoc,
          ← pb.w, ← Category.assoc, hx, MonObj.one_comp]
      obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hxq
      refine SubgroupFunctor.mem_range.mpr ⟨b, pb.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hp, MonObj.comp_one, hx]
      · rw [Category.assoc, hq, hb]
    · intro hx
      obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      rw [Category.assoc, hp, MonObj.comp_one]

end Langlands.Endoscopy.Global.AuxiliaryDualFibre

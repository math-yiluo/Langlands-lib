import Langlands.Ngo.Hitchin.PicardReductionCover
import Langlands.Ngo.Hitchin.ReductionSections
import Langlands.Ngo.Hitchin.ReductionDescent
import Langlands.GroupScheme.FieldSeparatedProof

/-! # The finite étale comparison from local constancy of sections -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Ngo.Hitchin
namespace PicardKernelRepresentation
variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  {j : J ⟶ K} (R : PicardKernelRepresentation X j)
  (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)

/-- Local triviality of the underlying bundle leaves a section of the target.
Local constancy of this section makes the point of the kernel locally constant. -/
theorem constant_kernel [Smooth J.X.hom] (h : HasLocallyConstantSections X K)
    (e : P.group.toGrp ⟶ Q.group.toGrp) (r : R.group.toGrp ⟶ kernel e)
    (hr : ∀ (T : Over (Spec (.of k))) (F : picardKernelFiber X j T),
      R.point F ≫ r.hom.hom ≫ (kernelι e).hom.hom = P.point (underlying F)) :
    ReductionDescent.LocallyConstantPoints (kernel r).X := by
  let _ := kernelAction X j
  intro T x U hu
  obtain ⟨D,hD⟩ := R.point_surjective T (x ≫ (kernelι r).hom.hom)
  have hF : P.point (underlying D) = 1 := by
    have hx : (x ≫ (kernelι r).hom.hom) ≫ r.hom.hom = 1 := (kernelPointsEquiv r T x).property
    rw [← hr T D, hD, ← Category.assoc, hx, MonObj.one_comp]
  let A : Sieve T := {
    arrows := fun {_} f => Sieve.pullback f U ∈ Scheme.fppfTopology.over _ _
    downward_closed := by
      intro S V f hf g
      rw [Sieve.pullback_comp]
      exact (Scheme.fppfTopology.over _).pullback_stable g hf }
  suffices hA : A ∈ Scheme.fppfTopology.over _ T from
    (Scheme.fppfTopology.over _).transitive hA U fun _ _ hh => hh
  refine P.cover_of_trivial (underlying D) hF A ?_
  intro S f s
  let E := QuotientObject.restrict J.toGrp K.X ((Over.pullback X.hom).map f) D
  have hE : R.point E = f ≫ R.point D :=
    congrArg ULift.down (R.represents.hom.naturality_apply f.op (Quotient.mk _ D))
  change Sieve.pullback f U ∈ Scheme.fppfTopology.over _ S
  refine h S (evaluation E s) _ ?_
  intro V g c hc
  let B := Over.mk (𝟙 (Spec (.of k)))
  let b : V ⟶ B := Over.homMk V.hom
  obtain ⟨F,t,hF,ht⟩ := exists_evaluation j P c
  have hker : R.point F ≫ r.hom.hom = 1 := by
    apply (cancel_mono (kernelι e).hom.hom).mp
    rw [Category.assoc, hr, hF, MonObj.one_comp]
  let y : B ⟶ (kernel r).X := (kernelPointsEquiv r B).symm ⟨R.point F,hker⟩
  have hy : y ≫ (kernelι r).hom.hom = R.point F :=
    congrArg Subtype.val ((kernelPointsEquiv r B).apply_symm_apply ⟨R.point F,hker⟩)
  obtain ⟨A,u,ha,hu'⟩ := R.restrict_evaluation E s g
  obtain ⟨C,v,hc',hv⟩ := R.restrict_evaluation F t b
  have hAC := R.point_eq_of_evaluation A C u v (by rw [hu',hv,ht]; exact hc)
  refine hu V (g ≫ f) y ?_
  apply (cancel_mono (kernelι r).hom.hom).mp
  rw [Category.assoc,Category.assoc,Category.assoc,hy, ← hD, ← hE, ← ha, hAC]
  exact hc'

end PicardKernelRepresentation

/-- Forgetting the trivialization is a finite étale cover of the ordinary kernel. -/
theorem picardReductionCover : PicardReductionCoverStatement.{u} := by
  intro k _ _ X J K _ _ _ _ j h P Q e he R r hr
  have hs : IsSeparated (kernel e).X.hom := fieldSeparated k (kernel e)
  have := R.affine
  have := R.finiteType
  have : IsAffineHom (kernel r).X.hom := by
    rw [← Over.w (kernelι r).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (kernel r).X.hom := by
    rw [← Over.w (kernelι r).hom.hom]
    infer_instance
  obtain ⟨hf,het⟩ := (R.constant_kernel P Q h e r hr).finiteEtale
  exact ReductionDescent.finite_etale r (R.forget_locallySurjective P Q e he r hr) hf het

end Langlands.Ngo.Hitchin

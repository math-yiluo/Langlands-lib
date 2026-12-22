import Langlands.Ngo.Hitchin.PicardKernelMapsProof

/-! # Local lifts to the group of reductions -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Ngo.Hitchin
namespace UnframedPicardRepresentation

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)
  {S T : Over (Spec (.of k))}

/-- To prove a sieve covering it suffices to work after representing a given
unframed class by a bundle. -/
theorem cover_of_realize (x : T ⟶ P.group.X) (U : Sieve T)
    (h : ∀ (S : Over (Spec (.of k))) (f : S ⟶ T) (F : Bun X J.toGrp S),
      P.point F = f ≫ x → Sieve.pullback f U ∈ Scheme.fppfTopology.over _ S) :
    U ∈ Scheme.fppfTopology.over _ T := by
  let := P.locallySurjective
  have hm := P.locallySurjective.imageSieve_mem (U := T)
    (ULift.up.{u+1} x : ((schemeYoneda _).obj P.group.X).obj (op T))
  refine (Scheme.fppfTopology.over _).transitive hm U ?_
  intro S f hf
  obtain ⟨q,hq⟩ := hf
  obtain ⟨F,rfl⟩ := Quotient.exists_rep q
  let E := bunStackEquivalence X J.toGrp S
  have he : classOf (F := bunStack X J.toGrp) (E.functor.obj (E.inverse.obj F)) =
      classOf (F := bunStack X J.toGrp) F := Quotient.sound ⟨E.counitIso.app F⟩
  exact h S f (E.inverse.obj F) ((congrArg (fun z => (P.classify.app (op S) z).down) he).trans
    (congrArg ULift.down hq))

/-- A bundle with trivial unframed class has a section locally on the parameter. -/
theorem cover_of_trivial [Smooth J.X.hom] (F : Bun X J.toGrp T) (hF : P.point F = 1)
    (U : Sieve T) (h : ∀ (S : Over (Spec (.of k))) (f : S ⟶ T),
      (Over.mk (𝟙 (family X S).left) ⟶ ((Bun.restrict X J.toGrp f).obj F).X) → U f) :
    U ∈ Scheme.fppfTopology.over _ T := by
  let G := (baseChange (family X T).hom).obj J.toGrp
  have : Smooth G.X.hom := MorphismProperty.pullback_snd (P := @Smooth) J.X.hom
    (family X T).hom ‹Smooth J.X.hom›
  let E := bunStackEquivalence X J.toGrp T
  let A := classOf (F := bunStack X J.toGrp) (E.functor.obj F)
  let B := classOf (F := bunStack X J.toGrp) (E.functor.obj (trivial G))
  have hh : P.classify.app (op T) A = P.classify.app (op T) B :=
    ULift.ext (hF.trans (P.point_trivial (T := T)).symm)
  let := P.locallyInjective
  have hm := CategoryTheory.Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over _)
    P.classify A B hh
  refine (Scheme.fppfTopology.over _).superset_covering ?_ hm
  intro S f hf
  let E' := bunStackEquivalence X J.toGrp S
  let r := Bun.restrict X J.toGrp f
  have he : classOf (F := bunStack X J.toGrp) (E'.functor.obj (r.obj F)) =
      classOf (F := bunStack X J.toGrp) (E'.functor.obj (r.obj (trivial G))) := hf
  obtain ⟨e⟩ := Quotient.exact he
  let i : r.obj (trivial G) ⟶ r.obj F := E'.functor.preimage e.inv
  let b := (Over.pullback X.hom).map f
  let z : Over.mk (𝟙 (family X S).left) ⟶ (r.obj (trivial G)).X :=
    Over.homMk (Limits.pullback.lift (b.left ≫ (1 : Over.mk (𝟙 _) ⟶ G.X).left) (𝟙 _) (by
      change (b.left ≫ _) ≫ G.X.hom = 𝟙 _ ≫ b.left
      rw [Category.assoc, Over.w, Category.id_comp]
      exact Category.comp_id _)) (Limits.pullback.lift_snd _ _ _)
  exact h S f (z ≫ i.iso.hom)

end UnframedPicardRepresentation
namespace PicardKernelRepresentation
variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  {j : J ⟶ K} (R : PicardKernelRepresentation X j)
  (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)
  {S T : Over (Spec (.of k))}

open TwistBaseChange in
private lemma pull_action {Y : Scheme.{u}} (b : Y ⟶ X.left) {W : Over Y}
    (g : W ⟶ ((baseChange b).obj J.toGrp).X)
    (y : W ⟶ (Over.pullback b).obj K.X) :
    letI := kernelAction X j
    letI := TwistBaseChange.action b J.toGrp K.X
    letI := ModObj.regular K.X
    letI := TwistBaseChange.action b K.toGrp K.X
    g • y = (g ≫ ((baseChange b).map (CommGroupScheme.groupHom j)).hom.hom) • y := by
  let _ := kernelAction X j
  let _ := ModObj.regular K.X
  apply (TwistBaseChange.point b K.X W).injective
  refine (point_smul b J.toGrp K.X g y).trans ?_
  refine (kernelAction_apply X j _ _).trans ?_
  refine Eq.trans ?_ (point_smul b K.toGrp K.X
    (g ≫ (Over.pullback b).map (CommGroupScheme.groupHom j).hom.hom) y).symm
  exact congrArg (fun z => z * TwistBaseChange.point b K.X W y)
    (point_map b (CommGroupScheme.groupHom j).hom.hom g).symm

/-- A trivialized extension determines a reduction with the given underlying bundle. -/
theorem of_section [Smooth K.X.hom] {F : Bun X J.toGrp T} {G : Bun X K.toGrp T}
    (a : UnframedPicardRepresentation.Extends j F G)
    (s : Over.mk (𝟙 (family X T).left) ⟶ G.X) :
    ∃ D : picardKernelFiber X j T, underlying D = F := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let b := (family X T).hom
  let H := (baseChange b).obj K.toGrp
  have : Smooth H.X.hom := MorphismProperty.pullback_snd (P := @Smooth) K.X.hom b ‹Smooth K.X.hom›
  let V := (trivial K.toGrp).pullback b
  let t : Over.mk (𝟙 (family X T).left) ⟶ V.X := (1 : Over.mk (𝟙 _) ⟶ H.X)
  let i : G ⟶ V := (G.ofSection s).symm ≫ V.ofSection t
  refine ⟨⟨F, a.hom ≫ i.iso.hom, ?_⟩, rfl⟩
  intro W g r
  rw [← Category.assoc, a.equivariant, i.equivariant, Category.assoc]
  exact (pull_action (j := j) b g (r ≫ a.hom ≫ i.iso.hom)).symm

/-- The map forgetting a reduction covers the ordinary kernel in the fppf topology. -/
theorem forget_locallySurjective [IsAffineHom J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    (e : P.group.toGrp ⟶ Q.group.toGrp)
    (he : ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T) (G : Bun X K.toGrp T),
      UnframedPicardRepresentation.Extends j F G → P.point F ≫ e.hom.hom = Q.point G)
    (r : R.group.toGrp ⟶ kernel e)
    (hr : ∀ (T : Over (Spec (.of k))) (F : picardKernelFiber X j T),
      R.point F ≫ r.hom.hom ≫ (kernelι e).hom.hom = P.point (underlying F)) :
    CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map r.hom.hom) := by
  constructor
  intro T z
  let x : T ⟶ (kernel e).X := z.down
  refine P.cover_of_realize (x ≫ (kernelι e).hom.hom) _ ?_
  intro S f F hF
  obtain ⟨G,⟨a⟩⟩ := UnframedPicardRepresentation.exists_extension j F
  have hG : Q.point G = 1 := by
    have hx : (x ≫ (kernelι e).hom.hom) ≫ e.hom.hom = 1 := (kernelPointsEquiv e T x).property
    rw [← he S F G a, hF, Category.assoc, hx, MonObj.comp_one]
  refine Q.cover_of_trivial G hG _ ?_
  intro V g t
  obtain ⟨D,hD⟩ := of_section (UnframedPicardRepresentation.restrictAlong j g a) t
  refine ⟨ULift.up (R.point D), ULift.ext ?_⟩
  change R.point D ≫ r.hom.hom = (g ≫ f) ≫ x
  apply (cancel_mono (kernelι e).hom.hom).mp
  rw [Category.assoc, hr, hD, P.point_restrict, hF, Category.assoc, Category.assoc]

end PicardKernelRepresentation
end Langlands.Ngo.Hitchin

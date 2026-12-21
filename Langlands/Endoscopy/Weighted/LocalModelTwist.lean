import Langlands.Endoscopy.Weighted.LocalModelAmbient
import Langlands.Endoscopy.Weighted.LocalModelChamber
import Langlands.Ngo.Endoscopy.Forms
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.Ngo.AffineTwistProof
import Langlands.Ngo.Endoscopy.GroupTwistProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.GroupScheme.Torus.Relative
import Langlands.AbelianScheme.KernelBaseChange

/-! # Twisting the split group and its torus by a torsor of pinned automorphisms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Nonstandard Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

universe u

section Twist

variable {S : Scheme.{u}}

/-- Automorphisms of a commutative group scheme as automorphisms of its group scheme. -/
def commAut (T : CommGroupScheme S) : Aut T →* Aut T.toGrp where
  toFun e := .of
    { hom := CommGroupScheme.groupHom e.asIso.hom
      inv := CommGroupScheme.groupHom e.asIso.inv
      hom_inv_id := congrArg Additive.toMul e.asIso.hom_inv_id
      inv_hom_id := congrArg Additive.toMul e.asIso.inv_hom_id }
  map_one' := rfl
  map_mul' _ _ := rfl

variable {X : Scheme.{u}} {k : Type u} [Field k] (D : BasedDatum.{u,u,u})
  (f : X ⟶ Spec (.of k))

/-- The pinned action on the split torus after scalar extension to `X`. -/
def torusAction : basedAutomorphisms D.datum D.base →*
    Aut ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp) :=
  ((GroupScheme.baseChange f).mapAut _).comp ((commAut _).comp (splitOuterTorus D k))

/-- The torus inclusion intertwines the two pinned actions. -/
theorem torusAction_square (d : basedAutomorphisms D.datum D.base) :
    (torusAction D f d).asIso.hom ≫
        (GroupScheme.baseChange f).map (splitPinning D k).inclusion =
      (GroupScheme.baseChange f).map (splitPinning D k).inclusion ≫
        (relativePinnedAction D f d).asIso.hom := by
  change (GroupScheme.baseChange f).map _ ≫ (GroupScheme.baseChange f).map _ =
    (GroupScheme.baseChange f).map _ ≫ (GroupScheme.baseChange f).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [splitOuterAction_square]
  change CommGroupScheme.groupHom (splitOuterTorus D k d).asIso.hom ≫ _ = _
  rw [splitOuterTorus_eq]
  rfl

variable {D f} {ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}

/-- A twist of a commutative group scheme is commutative. -/
theorem isCommMonObj_twist {J : Type*} [Group J] {P : EtaleRightTorsor X J} {Y : GroupScheme X}
    [IsCommMonObj Y.X] {a : J →* Aut Y} (B : TwistedGroup P a) : IsCommMonObj B.bundle.X := by
  rw [isCommMonObj_iff_isMulCommutative]
  intro Z
  refine ⟨⟨fun x y => ?_⟩⟩
  apply TwistedGroup.hom_ext_frames P
  intro T e g
  rw [MonObj.comp_mul, MonObj.comp_mul]
  obtain ⟨x', hx⟩ := (B.chart e).surjective (g ≫ x)
  obtain ⟨y', hy⟩ := (B.chart e).surjective (g ≫ y)
  rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm x' y']

variable (D f ρ)

theorem exists_torusTwist :
    ∃ B : TwistedGroup ρ (torusAction D f), IsAffineHom B.bundle.X.hom := by
  have : IsAffineHom (Tk (X := D.X) k).toGrp.X.hom :=
    Langlands.GroupScheme.Diagonalizable.isAffineHom _ _
  let : IsAffineHom ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (Tk (X := D.X) k).toGrp.X.hom f) inferInstance
  exact TwistedGroup.exists_of_descent affineTwist twistMap groupTwist ρ (torusAction D f)

variable {D f ρ}

/-- The twisted torus as a commutative group scheme. -/
def twistedTorus (B : TwistedGroup ρ (torusAction D f)) : CommGroupScheme X where
  toGrp := B.bundle
  comm := by
    have : IsCommMonObj ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X :=
      ((CommGroupScheme.baseChange f).obj (Tk (X := D.X) k)).comm
    exact isCommMonObj_twist B

/-- The descended torus inclusion, characterized in every frame. -/
theorem exists_torusMap (B : TwistedGroup ρ (torusAction D f)) (H : PinnedForm D f ρ) :
    ∃ j : B.bundle ⟶ H.bundle, ∀ {T : Over X} (e : ρ.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom) := by
  obtain ⟨q, hq, -⟩ := twistMap B.space H.space
    ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom (fun d => by
      have h := congrArg (fun m => m.hom.hom) (torusAction_square D f d)
      exact h)
  change B.bundle.X ⟶ H.bundle.X at q
  have hq' {T : Over X} (e : ρ.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X) :
      B.chart e x ≫ q =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom) :=
    hq e x
  have : IsMonHom q := Semidirect.isMonHom_of_mul_comp q (by
    intro T x y
    apply TwistedGroup.hom_ext_frames ρ
    intro S e g
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc]
    obtain ⟨x', hx⟩ := (B.chart e).surjective (g ≫ x)
    obtain ⟨y', hy⟩ := (B.chart e).surjective (g ≫ y)
    rw [← hx, ← hy, ← map_mul, hq', hq', hq', MonObj.mul_comp, map_mul])
  exact ⟨Grp.homMk q, fun e x => hq' e x⟩

/-- In every frame, a homomorphism characterized as in `exists_torusMap` is the base-changed
split torus inclusion, read through the chart isomorphisms of the two twists. -/
theorem chartIso_comp_torusMap (B : TwistedGroup ρ (torusAction D f)) (H : PinnedForm D f ρ)
    (j : B.bundle ⟶ H.bundle)
    (hj : ∀ {T : Over X} (e : ρ.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom))
    {T : Over X} (e : ρ.F.obj (op T)) :
    (B.chartIso e).hom ≫ (GroupScheme.baseChange T.hom).map j =
      (GroupScheme.baseChange T.hom).map
          ((GroupScheme.baseChange f).map (splitPinning D k).inclusion) ≫ (H.chartIso e).hom := by
  apply Grp.hom_ext
  have key (S : Over T.left) (z : S ⟶ ((GroupScheme.baseChange T.hom).obj
      ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp)).X) :
      z ≫ ((B.chartIso e).hom ≫ (GroupScheme.baseChange T.hom).map j).hom.hom =
        z ≫ ((GroupScheme.baseChange T.hom).map
          ((GroupScheme.baseChange f).map (splitPinning D k).inclusion) ≫
            (H.chartIso e).hom).hom.hom := by
    let e' : ρ.F.obj (op ((Over.map T.hom).obj S)) := TwistedSpace.frameOver ρ e S
    have hB (w : S ⟶ ((GroupScheme.baseChange T.hom).obj
        ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp)).X) :
        baseChangePointsEquiv T.hom B.bundle S (w ≫ (B.chartIso e).hom.hom.hom) =
          B.chart e' (baseChangePointsEquiv T.hom _ S w) :=
      (congrArg (baseChangePointsEquiv T.hom B.bundle S) (B.chartIso_apply e w)).trans
        ((baseChangePointsEquiv T.hom B.bundle S).apply_symm_apply _)
    have hH (w : S ⟶ ((GroupScheme.baseChange T.hom).obj
        ((GroupScheme.baseChange f).obj (splitGroup D k))).X) :
        baseChangePointsEquiv T.hom H.bundle S (w ≫ (H.chartIso e).hom.hom.hom) =
          H.chart e' (baseChangePointsEquiv T.hom _ S w) :=
      (congrArg (baseChangePointsEquiv T.hom H.bundle S) (H.chartIso_apply e w)).trans
        ((baseChangePointsEquiv T.hom H.bundle S).apply_symm_apply _)
    apply (baseChangePointsEquiv T.hom H.bundle S).injective
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      baseChangePointsEquiv_comp, hB, hj, hH, baseChangePointsEquiv_comp]
  simpa using key _ (𝟙 _)

/-- The twisted torus is a torus: over each member of an étale cover trivializing `ρ`, a frame
identifies it with a base change of the split torus. -/
theorem isTorus_twist (B : TwistedGroup ρ (torusAction D f)) :
    RelativeTorus.IsTorus B.bundle := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  refine ⟨𝒰, fun i => ?_⟩
  have hs : IsSplitTorus ((GroupScheme.baseChange (𝒰.f i)).obj
      ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp)) :=
    ((splitPinning D k).isSplitTorus.baseChange f).baseChange (𝒰.f i)
  exact hs.of_iso (B.chartIso (h𝒰 i).some).symm

end Twist

section Cover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A target-local property of scheme morphisms descending along surjective étale morphisms can
be checked on an étale covering family. -/
theorem property_of_etaleCover (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Etale ⊓ @Surjective)]
    {X S : Scheme.{u}} (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S)
    (f : X ⟶ S) (h : ∀ i, P (Limits.pullback.snd f (𝒰.f i))) : P f := by
  let p := Limits.Sigma.desc 𝒰.f
  let : Etale p := IsZariskiLocalAtSource.sigmaDesc 𝒰.map_prop
  let : Surjective p := ⟨fun s => by
    obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq s
    refine ⟨Limits.Sigma.ι 𝒰.X i x, ?_⟩
    simp only [p, ← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]⟩
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := P) (Q := @Etale ⊓ @Surjective) (g := p) ⟨inferInstance, inferInstance⟩
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) (sigmaOpenCover 𝒰.X)]
  intro i
  let e := Limits.pullbackLeftPullbackSndIso f p (Limits.Sigma.ι 𝒰.X i) ≪≫
    Limits.pullback.congrHom rfl (Limits.Sigma.ι_comp_desc 𝒰.f i)
  have he : e.hom ≫ Limits.pullback.snd f (𝒰.f i) =
      Limits.pullback.snd (Limits.pullback.snd f p) (Limits.Sigma.ι 𝒰.X i) := by
    simp [e]
    exact Limits.pullbackLeftPullbackSndIso_hom_snd f p (Limits.Sigma.ι 𝒰.X i)
  change P (Limits.pullback.snd (Limits.pullback.snd f p) (Limits.Sigma.ι 𝒰.X i))
  rw [← he, P.cancel_left_of_respectsIso]
  exact h i

/-- Closedness of a homomorphism of group schemes can be checked on an étale covering family. -/
theorem isClosedSubgroup_of_etaleCover {S : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) S) {H G : GroupScheme S} (i : H ⟶ G)
    (h : ∀ a, IsClosedSubgroup ((GroupScheme.baseChange (𝒰.f a)).map i)) :
    IsClosedSubgroup i := by
  change IsClosedImmersion i.hom.hom.left
  apply property_of_etaleCover @IsClosedImmersion (𝒰.pullback₁ G.X.hom) i.hom.hom.left
  intro a
  have ha : IsClosedImmersion ((Over.pullback (𝒰.f a)).map i.hom.hom).left := h a
  have hp := (GroupScheme.RelativeLevi.isPullback_over_baseChange (𝒰.f a) i.hom.hom).flip
  rw [← hp.isoPullback_hom_snd] at ha
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion _ _).mp ha

end Cover

section Closed

variable {X : Scheme.{u}} {k : Type u} [Field k] {D : BasedDatum.{u,u,u}}
  {f : X ⟶ Spec (.of k)} {ρ : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}

/-- The descended torus inclusion is a closed subgroup: over each member of an étale cover
trivializing `ρ`, it is identified with a base change of the closed split torus inclusion. -/
theorem isClosedSubgroup_torusMap (B : TwistedGroup ρ (torusAction D f)) (H : PinnedForm D f ρ)
    (j : B.bundle ⟶ H.bundle)
    (hj : ∀ {T : Over X} (e : ρ.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom)) :
    IsClosedSubgroup j := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  have hc : IsClosedSubgroup (splitPinning D k).inclusion := (splitPinning D k).isMaximalTorus.2.1
  apply isClosedSubgroup_of_etaleCover 𝒰 j
  intro a
  have h := chartIso_comp_torusMap B H j hj (h𝒰 a).some
  have h' : (GroupScheme.baseChange (𝒰.f a)).map j = (B.chartIso (h𝒰 a).some).inv ≫
      ((GroupScheme.baseChange (𝒰.f a)).map
        ((GroupScheme.baseChange f).map (splitPinning D k).inclusion) ≫
          (H.chartIso (h𝒰 a).some).hom) :=
    ((Iso.inv_comp_eq _).mpr h.symm).symm
  rw [h']
  exact IsClosedSubgroup.iso_comp (B.chartIso (h𝒰 a).some).symm
    (((hc.baseChange f).baseChange (𝒰.f a)).comp_iso _)

end Closed

end Langlands.Endoscopy.Weighted.LocalModel

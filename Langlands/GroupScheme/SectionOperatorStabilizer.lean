import Langlands.GroupScheme.SectionTorsorAction

/-! # The stabilizer on the open of comparison -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open SchemeAction

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z} {U : Z.left.Opens}
    {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

private theorem bijective_on_open {A B : Over Z.left} (m : A ⟶ B)
    [IsIso ((Over.pullback U.ι).map m)] (x : T ⟶ Z) (hx : Set.range x.left ⊆ U) :
    Function.Bijective (fun r : Over.mk x.left ⟶ A => r ≫ m) := by
  have he : (liftToOpen U x hx).left ≫ U.ι = x.left :=
    congrArg Over.Hom.left (liftToOpen_comp U x hx)
  rw [← he]
  let W : Over U.toScheme := Over.mk (liftToOpen U x hx).left
  let e := (Over.mapPullbackAdj U.ι).homEquiv W
  change Function.Bijective (fun r : (Over.map U.ι).obj W ⟶ A => r ≫ m)
  constructor
  · intro r s h
    apply (e A).injective
    apply (cancel_mono ((Over.pullback U.ι).map m)).mp
    change r ≫ m = s ≫ m at h
    unfold e
    rw [← (Over.mapPullbackAdj U.ι).homEquiv_naturality_right,
      ← (Over.mapPullbackAdj U.ι).homEquiv_naturality_right, h]
  · intro y
    refine ⟨(e A).symm (e B y ≫ inv ((Over.pullback U.ι).map m)), ?_⟩
    apply (e B).injective
    dsimp only [e]
    rw [(Over.mapPullbackAdj U.ι).homEquiv_naturality_right, Equiv.apply_symm_apply,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private def stabPoint (b : SchemeAction G Z) (x : T ⟶ Z)
    (v : Over.mk x.left ⟶ (stabilizerGroup b).X) : T ⟶ stab b :=
  Over.homMk v.left (by
    rw [← (stabProj b).w, ← Category.assoc]
    exact (congrArg (· ≫ Z.hom) (Over.w v)).trans x.w)

private theorem stabPoint_proj (b : SchemeAction G Z) (x : T ⟶ Z)
    (v : Over.mk x.left ⟶ (stabilizerGroup b).X) : stabPoint b x v ≫ stabProj b = x :=
  Over.OverMorphism.ext (Over.w v)

private theorem stabPoint_fixed (b : SchemeAction G Z) (x : T ⟶ Z)
    (v : Over.mk x.left ⟶ (stabilizerGroup b).X) : b.act (stabPoint b x v ≫ stabGroup b) x = x := by
  have h := congrArg (stabPoint b x v ≫ ·) (act_stabGroup_stabProj b)
  rwa [b.naturality, stabPoint_proj] at h

/-- Points of the universal stabilizer over `x` are the group elements fixing `x`. -/
def stabilizerPointsEquiv (b : SchemeAction G Z) (x : T ⟶ Z) :
    (Over.mk x.left ⟶ (stabilizerGroup b).X) ≃ {g : T ⟶ G.X // b.act g x = x} where
  toFun v := ⟨stabPoint b x v ≫ stabGroup b, stabPoint_fixed b x v⟩
  invFun g := Over.homMk (stabLift b g.val x g.property).left
    (congrArg Over.Hom.left (stabLift_stabProj b g.val x g.property))
  left_inv v := by
    apply Over.OverMorphism.ext
    exact congrArg (fun y : T ⟶ stab b => y.left) (stab_hom_ext b
      (stabLift_stabGroup b _ _ (stabPoint_fixed b x v))
      ((stabLift_stabProj b _ _ _).trans (stabPoint_proj b x v).symm))
  right_inv g := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact congrArg Over.Hom.left (stabLift_stabGroup b g.val x g.property)

namespace IsSectionExtension

variable (hf : IsSectionExtension b χ ε U f) (c : T ⟶ C) {V : Over T.left}
    (x : (Over.map T.hom).obj V ⟶ Z) (hx : x ≫ χ = basePoint V ≫ c)
    (hu : Set.range x.left ⊆ U)

private def testIso (hx : x ≫ χ = basePoint V ≫ c) :
    (Over.map c.left).obj V ≅ (Over.map χ.left).obj (Over.mk x.left) :=
  Over.isoMk (Iso.refl V.left) (by
    exact (Category.id_comp _).trans (congrArg Over.Hom.left hx))

private def argumentEquiv (hx : x ≫ χ = basePoint V ≫ c) :
    (V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) ≃
      (Over.mk x.left ⟶ ((baseChange χ.left).obj (fibreGroup b ε)).X) :=
  (baseChangePointsEquiv c.left (fibreGroup b ε) V).toEquiv.trans <|
    (Iso.homCongr (testIso c x hx) (Iso.refl _)).trans
      (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).symm.toEquiv

include hf hu in
private theorem comparison_bijective : Function.Bijective
    (fun v : Over.mk x.left ⟶ ((baseChange χ.left).obj (fibreGroup b ε)).X => v ≫ f.hom.hom) := by
  obtain ⟨e, _, he⟩ := hf
  have : IsIso ((baseChange U.ι).map f) := by
    rw [he]
    exact Iso.isIso_hom (Descent.pullbackComparison χ.left U.ι
      (openSubschemeι U ≫ χ).left rfl (fibreGroup b ε) ≪≫ e)
  have : IsIso ((Over.pullback U.ι).map f.hom.hom) :=
    inferInstanceAs (IsIso (((Grp.forget (Over U.toScheme)).map ((baseChange U.ι).map f))))
  exact bijective_on_open f.hom.hom x hu

/-- On the comparison open, evaluating at `x` identifies the points of the
section group over the invariant with all ambient group elements fixing `x`. -/
def sectionOperatorEquiv (hf : IsSectionExtension b χ ε U f)
    (hx : x ≫ χ = basePoint V ≫ c) (hu : Set.range x.left ⊆ U) :
    (V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) ≃
      {g : (Over.map T.hom).obj V ⟶ G.X // b.act g x = x} :=
  (argumentEquiv (b := b) (ε := ε) c x hx).trans <|
    (Equiv.ofBijective _ (comparison_bijective hf x hu)).trans (stabilizerPointsEquiv b x)

private theorem argumentEquiv_fst (j : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    (argumentEquiv (b := b) (ε := ε) c x hx j).left ≫ pullback.fst (fibreGroup b ε).X.hom χ.left =
      (baseChangePointsEquiv c.left (fibreGroup b ε) V j).left := by
  let v := baseChangePointsEquiv c.left (fibreGroup b ε) V j
  have h := (baseChangePointsEquiv χ.left (fibreGroup b ε) (Over.mk x.left)).apply_symm_apply
    (Iso.homCongr (testIso c x hx) (Iso.refl _) v)
  have he : Iso.homCongr (testIso c x hx) (Iso.refl _) v = (testIso c x hx).inv ≫ v := by
    rw [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  exact (congrArg Over.Hom.left (h.trans he)).trans (Category.id_comp _)

/-- The underlying group element of this equivalence is the section operator. -/
theorem sectionOperatorEquiv_apply (j : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    (hf.sectionOperatorEquiv c x hx hu j).val =
      baseChangePointsEquiv T.hom G V (sectionOperator b χ ε f c x hx j) := by
  unfold sectionOperator
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change ((argumentEquiv (b := b) (ε := ε) c x hx j).left ≫ f.hom.hom.left) ≫
    (stabGroup b).left = (pullback.lift _ _ _ ≫ f.hom.hom.left) ≫ (stabGroup b).left
  apply congrArg (fun z => (z ≫ f.hom.hom.left) ≫ (stabGroup b).left)
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact argumentEquiv_fst c x hx j
  · exact (Over.w _).trans (pullback.lift_snd _ _ _).symm

end IsSectionExtension

end Langlands.GroupScheme.ActionStabilizer

import Langlands.Ngo.Hitchin.PicardModel.FramedAtlas
import Langlands.Ngo.Hitchin.PicardModel.FrameGeometric
import Langlands.Ngo.Hitchin.PicardModel.AtlasRefinement

/-! # Frame covers over finite locally free markings -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin.Framing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {B Y : Scheme.{u}} {L : Over B ⥤ Over Y} {G : GroupScheme Y}
  {M : FamilyMarks L} {T U : Over B}

/-- The marked schemes form a cartesian family finite locally free over
the parameters. -/
structure FiniteMarks (M : FamilyMarks L) where
  π : ∀ T, (M.obj T).left ⟶ T.left
  finite : ∀ T, IsFinite (π T)
  flat : ∀ T, Flat (π T)
  lfp : ∀ T, LocallyOfFinitePresentation (π T)
  cartesian : ∀ {U T : Over B} (b : U ⟶ T), IsPullback (π U) (M.map b) b.left (π T)
  comp : ∀ {W U T : Over B} (a : W ⟶ U) (b : U ⟶ T), M.map (a ≫ b) = M.map a ≫ M.map b

namespace FiniteMarks
variable (N : FiniteMarks M)
attribute [local instance] finite flat lfp

private theorem square {D : Over B} (p : D ⟶ T) (b : U ⟶ T)
    (a : Over.mk b.left ⟶ Over.mk p.left) (j : U ⟶ D) (h : j.left = a.left) :
    M.map j ≫ (N.cartesian p).isoPullback.hom =
      (N.cartesian b).isoPullback.hom ≫ ((Over.pullback (N.π T)).map a).left := by
  have he : j ≫ p = b := by
    ext1
    rw [Over.comp_left, h]
    exact Over.w a
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← (N.cartesian j).w, h]
    simp
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← N.comp, he]
    simp

variable [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- Form the scheme of sections of the test torsor over its marking. -/
def frames (P : Fiber G (L.obj T)) :
    PresheafTorsor.SmoothAffineModel (FrameWeil.restricted (N.π T)
      ((Over.pullback (M.obj T).hom).obj P.X)) := by
  have : IsAffineHom ((GroupScheme.baseChange (L.obj T).hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (L.obj T).hom) ‹IsAffineHom G.X.hom›
  have : IsAffineHom ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ (FppfTorsor.affine P)
  have : Smooth ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ (smooth (L := L) (G := G) P)
  have : Surjective ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ P.surjective
  exact FrameWeil.model (N.π T) ((Over.pullback (M.obj T).hom).obj P.X)

/-- Geometric connectedness of the group passes to the frame scheme. -/
theorem frames_geometric [GeometricallyConnected G.X.hom] (P : Fiber G (L.obj T)) :
    GeometricallyConnected (N.frames P).scheme.hom := by
  have : IsAffineHom ((GroupScheme.baseChange (L.obj T).hom).obj G).X.hom :=
    MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›
  have : GeometricallyConnected ((GroupScheme.baseChange (L.obj T).hom).obj G).X.hom :=
    MorphismProperty.pullback_snd _ _ ‹GeometricallyConnected G.X.hom›
  have : IsAffineHom ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ (FppfTorsor.affine P)
  have : Smooth ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ (smooth (L := L) (G := G) P)
  have : GeometricallyConnected ((Over.pullback (M.obj T).hom).obj P.X).hom :=
    MorphismProperty.pullback_snd _ _ (FrameWeil.torsor_geometric P)
  exact FrameWeil.geometric (N.π T) ((Over.pullback (M.obj T).hom).obj P.X) (N.frames P)

include N in
/-- The frame scheme carries a universal map to the torsor over the mark. -/
theorem exists_map (P : Fiber G (L.obj T)) :
    ∃ (D : Over B) (p : D ⟶ T), Smooth p.left ∧ Surjective p.left ∧
      (GeometricallyConnected G.X.hom → GeometricallyConnected p.left) ∧
      ∃ l : (M.obj D).left ⟶ P.X.left, l ≫ P.X.hom = (M.obj D).hom ≫ (L.map p).left ∧
        ∀ {U : Over B} (b : U ⟶ T) (r : (M.obj U).left ⟶ P.X.left),
          r ≫ P.X.hom = (M.obj U).hom ≫ (L.map b).left →
          ∃ j : U ⟶ D, j ≫ p = b ∧ M.map j ≫ l = r := by
  let R := N.frames P
  let D : Over B := Over.mk (R.scheme.hom ≫ T.hom)
  let p : D ⟶ T := Over.homMk R.scheme.hom rfl
  let e := FrameWeil.eval R
  let l := (N.cartesian p).isoPullback.hom ≫ e.left ≫ pullback.fst P.X.hom (M.obj T).hom
  refine ⟨D, p, R.smooth, R.surjective, fun _ => N.frames_geometric P, l, ?_, ?_⟩
  · have h : e.left ≫ pullback.snd P.X.hom (M.obj T).hom =
        pullback.snd p.left (N.π T) := Over.w e
    unfold l
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.left, h,
      ← Category.assoc, IsPullback.isoPullback_hom_snd, M.comm]
  · intro U b r hr
    let f : (Over.pullback (N.π T)).obj (Over.mk b.left) ⟶
        (Over.pullback (M.obj T).hom).obj P.X :=
      Over.homMk (pullback.lift ((N.cartesian b).isoPullback.inv ≫ r)
        (pullback.snd b.left (N.π T)) (by
          rw [Category.assoc, hr, ← M.comm, ← Category.assoc, IsPullback.isoPullback_inv_snd]))
        (pullback.lift_snd _ _ _)
    obtain ⟨a, ha⟩ := FrameWeil.factor R f
    let j : U ⟶ D := Over.homMk a.left (by
      change _ ≫ R.scheme.hom ≫ T.hom = _
      rw [← Category.assoc, Over.w a]
      exact Over.w b)
    have hj : j ≫ p = b := Over.OverMorphism.ext (Over.w a)
    have h : ((Over.pullback (N.π T)).map a).left ≫ e.left = f.left :=
      congrArg (fun z => z.left) ha
    refine ⟨j, hj, ?_⟩
    unfold l
    rw [← Category.assoc, N.square p b a j rfl, Category.assoc, ← Category.assoc _ e.left, h]
    have hf : f.left ≫ pullback.fst P.X.hom (M.obj T).hom =
        (N.cartesian b).isoPullback.inv ≫ r := pullback.lift_fst _ _ _
    rw [hf, Iso.hom_inv_id_assoc]

include N in
theorem exists_cover (P : Fiber G (L.obj T)) :
    ∃ D : FrameCover G M P, GeometricallyConnected G.X.hom → GeometricallyConnected D.p.left := by
  obtain ⟨D, p, hs, hp, hc, l, hl, h⟩ := N.exists_map P
  let m := (P.pullbackPointsEquiv (L.map p).left (M.obj D)).symm (Over.homMk l hl)
  have hm : m.left ≫ FppfTorsor.projection G (L.map p) P = l :=
    congrArg (fun x => x.left)
      ((P.pullbackPointsEquiv (L.map p).left (M.obj D)).apply_symm_apply (Over.homMk l hl))
  refine ⟨⟨D, p, hs, hp, m, ?_⟩, hc⟩
  intro U b r hr
  rw [hm]
  exact h b r hr

/-- A finite locally free marking gives smooth surjective frame covers. -/
def cover (P : Fiber G (L.obj T)) : FrameCover G M P :=
  (N.exists_cover P).choose

theorem cover_geometric [GeometricallyConnected G.X.hom] (P : Fiber G (L.obj T)) :
    GeometricallyConnected (N.cover P).p.left :=
  (N.exists_cover P).choose_spec inferInstance

/-- A classifier for finite locally free frames gives an atlas on the
original unframed presheaf. -/
def atlas (C : Classifier G M) : FamilyAtlas (isoClasses (stack L G)) :=
  C.atlas fun Q => ⟨N.cover Q⟩

end FiniteMarks

variable {X Z : Over B} (z : Z ⟶ X)

/-- Use the base changes of `Z ⟶ X` as marks of the family over the
parameter tests. -/
def baseMarks : FamilyMarks (Over.pullback X.hom) where
  obj T := Over.mk (pullback.lift (pullback.fst T.hom Z.hom)
    (pullback.snd T.hom Z.hom ≫ z.left) (by rw [Category.assoc, Over.w, pullback.condition]))
  map f := ((Over.pullback Z.hom).map f).left
  comm f := by
    apply pullback.hom_ext <;> simp

variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]

/-- A finite locally free mark stays finite locally free on each test. -/
def baseFiniteMarks : FiniteMarks (baseMarks z) where
  π T := projection Z T
  finite T := inferInstanceAs (IsFinite (pullback.fst T.hom Z.hom))
  flat T := inferInstanceAs (Flat (pullback.fst T.hom Z.hom))
  lfp T := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom Z.hom))
  cartesian b := (family_isPullback Z b).flip
  comp a b := congrArg (fun f => f.left) ((Over.pullback Z.hom).map_comp a b)

/-- Classification with a finite locally free mark gives an atlas on
the isomorphism classes of bundles, even for a nonreduced mark. -/
def finiteAtlas {H : GroupScheme X.left} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (C : Classifier H (baseMarks z)) : FamilyAtlas (isoClasses (bunStack X H)) :=
  (baseFiniteMarks z).atlas C

end Langlands.Ngo.Hitchin.Framing

namespace Langlands.Ngo.Hitchin.ReductionAtlas
open Framing

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} {i : J ⟶ K}

/-- Only the universal framed family needs to admit a reduction after a
smooth surjective change of parameters. -/
theorem of_framed [Smooth K.X.hom] [IsAffineHom K.X.hom]
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    (z : Z ⟶ X) (C : Classifier K.toGrp (baseMarks z)) (hC : LocallyOfFiniteType C.chart.hom)
    {V : Over (Spec (.of k))} (v : V ⟶ C.chart) [Smooth v.left] [Surjective v.left]
    (P : Bun X J.toGrp V)
    (a : Along ((GroupScheme.baseChange (family X V).hom).map (CommGroupScheme.groupHom i))
      P ((Bun.restrict X K.toGrp v).obj C.universal.torsor)) :
    Nonempty (ReductionAtlas X i) := by
  have h : LocallyOfFiniteType V.hom := by
    rw [← Over.w v]
    infer_instance
  let A : FamilyAtlas (picardIsoClasses X K) := finiteAtlas z C
  let w : V ⟶ A.chart := v
  have : Smooth w.left := ‹Smooth v.left›
  have : Surjective w.left := ‹Surjective v.left›
  exact ⟨A.refine w, h, P, (Bun.restrict X K.toGrp v).obj C.universal.torsor, a, rfl⟩

end Langlands.Ngo.Hitchin.ReductionAtlas

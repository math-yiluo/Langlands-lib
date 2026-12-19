import Langlands.Ngo.Hitchin.GmFrameEssSurj

/-! # Frames of pulled-back line bundles -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin.GmFrame

section Generic

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

/-- Precomposition with an arrow `M' ⟶ M` on the presheaves of morphisms. -/
def presheafHomPrecomp {S : C} {M M' : F.obj (.mk (op S))} (e : M' ⟶ M)
    (N : F.obj (.mk (op S))) : F.presheafHom M N ⟶ F.presheafHom M' N where
  app T := ↾fun x => (F.map T.unop.hom.op.toLoc).toFunctor.map e ≫ x
  naturality T₁ T₂ t := by
    ext x
    exact ((pullHom_comp ((F.map T₁.unop.hom.op.toLoc).toFunctor.map e) x t.unop.left
      T₂.unop.hom T₂.unop.hom T₂.unop.hom (Over.w t.unop) (Over.w t.unop)
      (Over.w t.unop)).trans (congrArg (· ≫ _)
        (pullHom_map e T₁.unop.hom t.unop.left T₂.unop.hom (Over.w t.unop)))).symm

/-- The inverse of the restriction comparison of presheaves of morphisms is conjugation by
the composition isomorphisms. -/
lemma overMapCompPresheafHomIso_inv_app {S S' : C} (M N : F.obj (.mk (op S))) (q : S' ⟶ S)
    (T : Over S') (φ : (F.presheafHom ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N)).obj (op T)) :
    (F.overMapCompPresheafHomIso M N q).inv.app (op T) φ =
      (F.mapComp' q.op.toLoc T.hom.op.toLoc ((Over.map q).obj T).hom.op.toLoc).hom.toNatTrans.app
          M ≫ φ ≫
        (F.mapComp' q.op.toLoc T.hom.op.toLoc ((Over.map q).obj T).hom.op.toLoc).inv.toNatTrans.app
          N :=
  rfl

/-- Restricting a morphism followed by the pullback of an arrow `v`. -/
lemma overMapCompPresheafHomIso_inv_app_comp {S S' : C} (M : F.obj (.mk (op S)))
    {N N' : F.obj (.mk (op S))} (v : N ⟶ N') (q : S' ⟶ S) (T : Over S')
    (φ : (F.presheafHom ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N)).obj (op T)) :
    (F.overMapCompPresheafHomIso M N' q).inv.app (op T)
        (φ ≫ (F.map T.hom.op.toLoc).toFunctor.map ((F.map q.op.toLoc).toFunctor.map v)) =
      (F.overMapCompPresheafHomIso M N q).inv.app (op T) φ ≫
        (F.map ((Over.map q).obj T).hom.op.toLoc).toFunctor.map v := by
  rw [overMapCompPresheafHomIso_inv_app, overMapCompPresheafHomIso_inv_app]
  have nat := (F.mapComp' q.op.toLoc T.hom.op.toLoc
    ((Over.map q).obj T).hom.op.toLoc).inv.toNatTrans.naturality v
  simp only [Category.assoc]
  exact congrArg (fun k => _ ≫ φ ≫ k) nat

end Generic

section MappedAction

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {G : GroupScheme S} (P : FppfTorsor G)

/-- Under the pullback adjunction, the induced action on a pulled-back torsor is the
original action. -/
lemma pullback_smul_transpose {T : Over S'} (h : T ⟶ ((baseChange b).obj G).X)
    (x : T ⟶ (P.pullback b).X) :
    ((Over.mapPullbackAdj b).homEquiv T P.X).symm (h • x) =
      baseChangePointsEquiv b G T h • ((Over.mapPullbackAdj b).homEquiv T P.X).symm x := by
  apply Over.OverMorphism.ext
  have hh : h.left ≫ Limits.pullback.snd G.X.hom b = T.hom := Over.w h
  have hx : x.left ≫ Limits.pullback.snd P.X.hom b = T.hom := Over.w x
  change ((lift h x).left ≫ (Functor.LaxMonoidal.μ (Over.pullback b) G.X P.X).left ≫
      ((Over.pullback b).map γ[G.X, P.X]).left) ≫ Limits.pullback.fst P.X.hom b =
    Limits.pullback.lift (h.left ≫ Limits.pullback.fst G.X.hom b) (x.left ≫ Limits.pullback.fst P.X.hom b)
      (by
        calc
          (h.left ≫ Limits.pullback.fst G.X.hom b) ≫ G.X.hom = T.hom ≫ b := by
            rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hh]
          _ = (x.left ≫ Limits.pullback.fst P.X.hom b) ≫ P.X.hom := by
            rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hx]) ≫
      γ[G.X, P.X].left
  simp only [Over.pullback_map_left, Category.assoc, Limits.pullback.lift_fst]
  simp only [← Category.assoc]
  congr 1
  apply Limits.pullback.hom_ext
  · have e := Over.μ_pullback_left_fst_fst (f := b) G.X P.X
    simp only [Category.assoc] at e ⊢
    erw [e]
    simp
    erw [Limits.pullback.lift_fst_assoc]
  · have e := Over.μ_pullback_left_fst_snd (f := b) G.X P.X
    simp only [Category.assoc] at e ⊢
    erw [e]
    simp
    erw [Limits.pullback.lift_snd_assoc]

end MappedAction

section Pull

variable {Y Z : Scheme.{u}} (f : Z ⟶ Y)

/-- The pullback of the trivial line is the trivial line. -/
abbrev trivialPull : (PicardGroupoid.pullback f).obj (Core.mk (LineBundle.trivial Y)) ⟶
    Core.mk (LineBundle.trivial Z) :=
  ⟨LineBundle.pullbackTrivialIso f⟩

/-- Frames of a pulled-back line are frames of the line over the composites. -/
def pullFrames (L : PicardGroupoid Y) :
    framePresheaf ((PicardGroupoid.pullback f).obj L) ⟶ (Over.map f).op ⋙ framePresheaf L :=
  Functor.whiskerRight (presheafHomPrecomp (F := PicardGroupoid.pseudofunctor) (trivialPull f)
      ((PicardGroupoid.pullback f).obj L) ≫
    (PicardGroupoid.pseudofunctor.overMapCompPresheafHomIso
      (Core.mk (LineBundle.trivial Y)) L f).inv) uliftFunctor.{u + 1}

lemma pullFrames_app (L : PicardGroupoid Y) (T : Over Z)
    (s : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Z)) ⟶
      (PicardGroupoid.pullback T.hom).obj ((PicardGroupoid.pullback f).obj L)) :
    ((pullFrames f L).app (op T) (ULift.up s)).down =
      (PicardGroupoid.pseudofunctor.overMapCompPresheafHomIso
        (Core.mk (LineBundle.trivial Y)) L f).inv.app (op T)
        ((PicardGroupoid.pullback T.hom).map (trivialPull f) ≫ s) :=
  rfl

/-- Scalars pass through the identification of frames of a pulled-back line. -/
lemma pullFrames_scalar (L : PicardGroupoid Y) (T : Over Z) (r : Γ(T.left, ⊤)ˣ)
    (s : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Z)) ⟶
      (PicardGroupoid.pullback T.hom).obj ((PicardGroupoid.pullback f).obj L)) :
    ((pullFrames f L).app (op T) (ULift.up
        (PicardGroupoid.unitHomEquiv ((LineBundle.pullback T.hom).obj (LineBundle.trivial Z)) r ≫
          s))).down =
      PicardGroupoid.unitHomEquiv ((LineBundle.pullback (T.hom ≫ f)).obj (LineBundle.trivial Y))
        r ≫ ((pullFrames f L).app (op T) (ULift.up s)).down := by
  rw [pullFrames_app, pullFrames_app, overMapCompPresheafHomIso_inv_app,
    overMapCompPresheafHomIso_inv_app]
  have comm := unitHomEquiv_comm
    (L := (LineBundle.pullback (T.hom ≫ f)).obj (LineBundle.trivial Y))
    (M := (LineBundle.pullback T.hom).obj (LineBundle.trivial Z))
    ((PicardGroupoid.pseudofunctor.mapComp' f.op.toLoc T.hom.op.toLoc
      ((Over.map f).obj T).hom.op.toLoc).hom.toNatTrans.app (Core.mk (LineBundle.trivial Y)) ≫
      (PicardGroupoid.pullback T.hom).map (trivialPull f)) r
  simp only [Category.assoc] at comm ⊢
  rw [reassoc_of% comm]

/-- Arrows of lines pass through the identification of frames of a pulled-back line. -/
lemma pullFrames_map {L M : PicardGroupoid Y} (v : L ⟶ M) (T : Over Z)
    (s : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Z)) ⟶
      (PicardGroupoid.pullback T.hom).obj ((PicardGroupoid.pullback f).obj L)) :
    ((pullFrames f M).app (op T) (ULift.up
        (s ≫ (PicardGroupoid.pullback T.hom).map ((PicardGroupoid.pullback f).map v)))).down =
      ((pullFrames f L).app (op T) (ULift.up s)).down ≫
        (PicardGroupoid.pullback (T.hom ≫ f)).map v := by
  rw [pullFrames_app, pullFrames_app, ← Category.assoc]
  exact overMapCompPresheafHomIso_inv_app_comp (F := PicardGroupoid.pseudofunctor)
    (Core.mk (LineBundle.trivial Y)) v f T _

/-- The pullback of the frame torsor represents frames over the composites. -/
def pullRep (L : PicardGroupoid Y) :
    ((Over.map f).op ⋙ framePresheaf L).RepresentableBy
      ((Over.pullback f).obj (frameTorsor L).X) where
  homEquiv {T} := ((Over.mapPullbackAdj f).homEquiv T (frameTorsor L).X).symm.trans
    (frameRep L).homEquiv
  homEquiv_comp {T T'} a x := by
    change (frameRep L).homEquiv (((Over.mapPullbackAdj f).homEquiv _ _).symm (a ≫ x)) = _
    rw [Adjunction.homEquiv_naturality_left_symm, (frameRep L).homEquiv_comp]
    rfl

/-- The comparison from frames of the pulled-back line to the pulled-back frame torsor. -/
def pullMap (L : PicardGroupoid Y) :
    (frameTorsor ((PicardGroupoid.pullback f).obj L)).X ⟶
      (Over.pullback f).obj (frameTorsor L).X :=
  representedMap (frameRep _) (pullRep f L) (pullFrames f L)

lemma pullMap_spec (L : PicardGroupoid Y) {T : Over Z}
    (p : T ⟶ (frameTorsor ((PicardGroupoid.pullback f).obj L)).X) :
    (pullRep f L).homEquiv (p ≫ pullMap f L) =
      (pullFrames f L).app (op T) ((frameRep _).homEquiv p) :=
  representedMap_spec _ _ _ p

lemma pullRep_smul (L : PicardGroupoid Y) {T : Over Z} (g : T ⟶ (Gm Z).X)
    (y : T ⟶ ((GmTorsor.pull f).obj (frameTorsor L)).X) :
    ((pullRep f L).homEquiv (g • y)).down =
      PicardGroupoid.unitHomEquiv ((LineBundle.pullback (T.hom ≫ f)).obj (LineBundle.trivial Y))
        (Gm.pointsEquiv Z T g) ≫ ((pullRep f L).homEquiv y).down := by
  refine (congrArg (fun z => ((pullRep f L).homEquiv z).down)
    (FppfTorsor.changeGroup_smul ((frameTorsor L).pullback f) (Gm.baseChangeIso f) g y)).trans ?_
  change frameEquiv L _ (((Over.mapPullbackAdj f).homEquiv _ _).symm
      ((g ≫ (Gm.baseChangeIso f).inv.hom.hom) • (show T ⟶ ((frameTorsor L).pullback f).X from y))) =
    _ ≫ frameEquiv L _ (((Over.mapPullbackAdj f).homEquiv _ _).symm y)
  rw [pullback_smul_transpose, frameEquiv_smul]
  congr 2
  exact Gm.baseChangeUnitsEquiv_baseChangeIso_inv f T g

lemma pullMap_equivariant (L : PicardGroupoid Y) {T : Over Z} (g : T ⟶ (Gm Z).X)
    (x : T ⟶ (frameTorsor ((PicardGroupoid.pullback f).obj L)).X) :
    (g • x) ≫ pullMap f L =
      g • (show T ⟶ ((GmTorsor.pull f).obj (frameTorsor L)).X from x ≫ pullMap f L) := by
  apply (pullRep f L).homEquiv.injective
  apply ULift.ext
  rw [pullRep_smul]
  change ((pullRep f L).homEquiv ((g • x) ≫ pullMap f L)).down =
    _ ≫ ((pullRep f L).homEquiv (x ≫ pullMap f L)).down
  rw [pullMap_spec, pullMap_spec]
  rw [(frameAction _).realize_smul (frameRep _) g x]
  exact pullFrames_scalar f L T (Gm.pointsEquiv Z T g) (frameEquiv _ T x)

/-- The frame torsor of a pulled-back line is the pulled-back frame torsor. -/
def pullComponent (L : PicardGroupoid Y) :
    (frameFunctor Z).obj ((PicardGroupoid.pullback f).obj L) ⟶
      (GmTorsor.pull f).obj ((frameFunctor Y).obj L) :=
  FppfTorsor.EquivariantMap.toHom (P := frameTorsor ((PicardGroupoid.pullback f).obj L))
    (Q := (GmTorsor.pull f).obj (frameTorsor L))
    ⟨pullMap f L, fun g x => pullMap_equivariant f L g x⟩

lemma pullRep_down (L : PicardGroupoid Y) {T : Over Z}
    (q : T ⟶ (Over.pullback f).obj (frameTorsor L).X) :
    ((pullRep f L).homEquiv q).down =
      frameEquiv L ((Over.map f).obj T) (((Over.mapPullbackAdj f).homEquiv T _).symm q) :=
  rfl

lemma pullRep_map {L M : PicardGroupoid Y} (v : L ⟶ M) {T : Over Z}
    (q : T ⟶ (Over.pullback f).obj (frameTorsor L).X) :
    ((pullRep f M).homEquiv (q ≫ (Over.pullback f).map ((frameFunctor Y).map v).iso.hom)).down =
      ((pullRep f L).homEquiv q).down ≫ (PicardGroupoid.pullback (T.hom ≫ f)).map v := by
  rw [pullRep_down, pullRep_down, Adjunction.homEquiv_naturality_right_symm]
  exact frameEquiv_map v _ _

lemma pullComponent_naturality_aux {L M : PicardGroupoid Y} (v : L ⟶ M) {T : Over Z}
    (p : T ⟶ (frameTorsor ((PicardGroupoid.pullback f).obj L)).X) :
    ((pullRep f M).homEquiv ((p ≫
        ((frameFunctor Z).map ((PicardGroupoid.pullback f).map v)).iso.hom) ≫ pullMap f M)).down =
      ((pullRep f M).homEquiv ((p ≫ pullMap f L) ≫
        (Over.pullback f).map ((frameFunctor Y).map v).iso.hom)).down := by
  rw [pullRep_map, pullMap_spec, pullMap_spec]
  change ((pullFrames f M).app (op T) (ULift.up (frameEquiv _ T (p ≫ _)))).down =
    ((pullFrames f L).app (op T) (ULift.up (frameEquiv _ T p))).down ≫ _
  rw [frameEquiv_map, pullFrames_map]

lemma pullComponent_naturality {L M : PicardGroupoid Y} (v : L ⟶ M) :
    (frameFunctor Z).map ((PicardGroupoid.pullback f).map v) ≫ pullComponent f M =
      pullComponent f L ≫ (GmTorsor.pull f).map ((frameFunctor Y).map v) := by
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply (pullRep f M).homEquiv.injective
  apply ULift.ext
  have h := pullComponent_naturality_aux f v (𝟙 _)
  simp only [Category.id_comp] at h
  exact h

/-- Frame torsors are compatible with pullback. -/
def pullIso : PicardGroupoid.pullback f ⋙ frameFunctor Z ≅ frameFunctor Y ⋙ GmTorsor.pull f :=
  NatIso.ofComponents (fun L => asIso (pullComponent f L))
    (fun v => pullComponent_naturality f v)

end Pull

end Langlands.Ngo.Hitchin.GmFrame

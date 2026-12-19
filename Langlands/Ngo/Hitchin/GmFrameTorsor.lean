import Langlands.Ngo.Hitchin.GmFrames
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.AlgebraicGeometry.Picard.LineBundleFpqcStackProof

/-! # The torsor of frames of a line bundle -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin.GmFrame

section PullHom

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

/-- Pulling back morphisms between pullbacks respects composition. -/
lemma pullHom_comp ⦃X₁ X₂ X₃ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃M₃ : F.obj (.mk (op X₃))⦄ ⦃Z : C⦄ ⦃f₁ : Z ⟶ X₁⦄ ⦃f₂ : Z ⟶ X₂⦄ ⦃f₃ : Z ⟶ X₃⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    ⦃Z' : C⦄ (g : Z' ⟶ Z) (gf₁ : Z' ⟶ X₁) (gf₂ : Z' ⟶ X₂) (gf₃ : Z' ⟶ X₃)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₃ : g ≫ f₃ = gf₃) :
    pullHom (φ ≫ ψ) g gf₁ gf₃ h₁ h₃ = pullHom φ g gf₁ gf₂ h₁ h₂ ≫ pullHom ψ g gf₂ gf₃ h₂ h₃ := by
  simp only [pullHom, Functor.map_comp, Category.assoc]
  congr 2
  simp

/-- Pulling back the pullback of a morphism gives the pullback along the composite. -/
lemma pullHom_map ⦃X : C⦄ ⦃M N : F.obj (.mk (op X))⦄ (v : M ⟶ N) ⦃Z : C⦄ (f : Z ⟶ X)
    ⦃Z' : C⦄ (g : Z' ⟶ Z) (gf : Z' ⟶ X) (h : g ≫ f = gf) :
    pullHom ((F.map f.op.toLoc).toFunctor.map v) g gf gf h h =
      (F.map gf.op.toLoc).toFunctor.map v := by
  have e : (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app M ≫
      (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map v) =
      (F.map gf.op.toLoc).toFunctor.map v ≫
        (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app N :=
    ((F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.naturality v).symm
  simp only [pullHom]
  rw [reassoc_of% e]
  simp [← Cat.Hom₂.comp_app]

end PullHom

section Units

variable {X : Scheme.{u}}

lemma unitHomEquiv_one (L : LineBundle X) : PicardGroupoid.unitHomEquiv L 1 = 𝟙 _ := by
  apply Core.hom_ext
  change ((LineBundle.unitAutEquiv L) 1).asIso.hom = 𝟙 L
  rw [map_one]
  rfl

lemma unitHomEquiv_mul (L : LineBundle X) (a b : Γ(X, ⊤)ˣ) :
    PicardGroupoid.unitHomEquiv L (a * b) =
      PicardGroupoid.unitHomEquiv L b ≫ PicardGroupoid.unitHomEquiv L a := by
  apply Core.hom_ext
  change ((LineBundle.unitAutEquiv L) (a * b)).asIso.hom =
    ((LineBundle.unitAutEquiv L) b).asIso.hom ≫ ((LineBundle.unitAutEquiv L) a).asIso.hom
  rw [map_mul]
  rfl

end Units

variable {Y : Scheme.{u}}

/-- The scalar automorphism of the pulled-back trivial line given by a point of `𝔾_m`. -/
abbrev scalar (T : Over Y) (g : T ⟶ (Gm Y).X) :
    (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) :=
  PicardGroupoid.unitHomEquiv ((LineBundle.pullback T.hom).obj (LineBundle.trivial Y))
    (Gm.pointsEquiv Y T g)

/-- Frames of a line bundle on the schemes over the base, in the lifted universe. -/
abbrev framePresheaf (L : PicardGroupoid Y) : (Over Y)ᵒᵖ ⥤ Type (u + 1) :=
  PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial Y)) L ⋙
    uliftFunctor.{u + 1}

lemma scalar_one (T : Over Y) : scalar T 1 = 𝟙 _ := by
  rw [scalar, map_one]
  exact unitHomEquiv_one _

lemma scalar_mul (T : Over Y) (g h : T ⟶ (Gm Y).X) :
    scalar T (g * h) = scalar T g ≫ scalar T h := by
  rw [scalar, map_mul, mul_comm, unitHomEquiv_mul]

lemma scalar_naturality {T T' : Over Y} (t : T' ⟶ T) (g : T ⟶ (Gm Y).X) :
    pullHom (F := PicardGroupoid.pseudofunctor) (scalar T g) t.left T'.hom T'.hom (Over.w t)
      (Over.w t) = scalar T' (t ≫ g) := by
  rw [scalar, PicardGroupoid.pullHom_unitHomEquiv (LineBundle.trivial Y) T.hom t.left T'.hom
    (Over.w t), scalar, Gm.pointsEquiv_naturality]

/-- The scalar action of `𝔾_m` on frames. -/
def frameAction (L : PicardGroupoid Y) : PresheafTorsor.Action (Gm Y).toGrp (framePresheaf L) where
  act {Z} g x := ULift.up (scalar Z g ≫ x.down)
  one_act {Z} x := by
    apply ULift.ext
    change scalar Z 1 ≫ x.down = x.down
    rw [scalar_one, Category.id_comp]
  mul_act {Z} g h x := by
    apply ULift.ext
    change scalar Z (g * h) ≫ x.down = scalar Z g ≫ scalar Z h ≫ x.down
    rw [scalar_mul, Category.assoc]
  naturality {Z Z'} t g x := by
    apply ULift.ext
    change pullHom (F := PicardGroupoid.pseudofunctor) (scalar Z g ≫ x.down) t.left Z'.hom Z'.hom
      (Over.w t) (Over.w t) = scalar Z' (t ≫ g) ≫
        pullHom (F := PicardGroupoid.pseudofunctor) x.down t.left Z'.hom Z'.hom (Over.w t) (Over.w t)
    rw [pullHom_comp _ _ t.left Z'.hom Z'.hom Z'.hom (Over.w t) (Over.w t) (Over.w t),
      scalar_naturality]
  simplyTransitive {Z} x y := by
    let e := PicardGroupoid.unitHomEquiv ((LineBundle.pullback Z.hom).obj (LineBundle.trivial Y))
    have hx : ∀ g : Z ⟶ (Gm Y).X, scalar Z g = e (Gm.pointsEquiv Y Z g) := fun _ => rfl
    refine ⟨(Gm.pointsEquiv Y Z).symm (e.symm (y.down ≫ inv x.down)), ?_, ?_⟩
    · apply ULift.ext
      change scalar Z _ ≫ x.down = y.down
      rw [hx, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
    · intro g hg
      have hg' : scalar Z g ≫ x.down = y.down := congrArg ULift.down hg
      apply (Gm.pointsEquiv Y Z).injective
      apply e.injective
      rw [MulEquiv.apply_symm_apply, Equiv.apply_symm_apply, ← hx, ← hg', Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]

section LocalModel

/-- The orbit map of a section under a simply transitive action is a bijection. -/
def orbitEquiv {S : Scheme.{u}} {G : GroupScheme S} {F : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (A : PresheafTorsor.Action G F) {Z : Over S} (x : F.obj (op Z)) :
    (Z ⟶ G.X) ≃ F.obj (op Z) :=
  Equiv.ofBijective (fun g => A.act g x)
    ⟨fun _ h hgh => (A.simplyTransitive x (A.act h x)).unique hgh rfl,
      fun y => (A.simplyTransitive x y).exists⟩

/-- Points of the multiplicative group of `U` are points of the multiplicative group of
the base, both being global units. -/
def gmPointsTransfer {U : Scheme.{u}} (j : U ⟶ Y) (T : Over U) :
    (T ⟶ (Gm U).X) ≃ ((Over.map j).obj T ⟶ (Gm Y).X) :=
  (Gm.pointsEquiv U T).toEquiv.trans (Gm.pointsEquiv Y ((Over.map j).obj T)).toEquiv.symm

lemma gmPointsTransfer_comp {U : Scheme.{u}} (j : U ⟶ Y) {T T' : Over U} (f : T' ⟶ T)
    (x : T ⟶ (Gm U).X) :
    gmPointsTransfer j T' (f ≫ x) = (Over.map j).map f ≫ gmPointsTransfer j T x := by
  apply (Gm.pointsEquiv Y _).injective
  change Gm.pointsEquiv Y _ ((Gm.pointsEquiv Y _).symm (Gm.pointsEquiv U T' (f ≫ x))) =
    Gm.pointsEquiv Y _ ((Over.map j).map f ≫ (Gm.pointsEquiv Y _).symm (Gm.pointsEquiv U T x))
  rw [MulEquiv.apply_symm_apply, Gm.pointsEquiv_naturality, Gm.pointsEquiv_naturality,
    MulEquiv.apply_symm_apply]
  rfl

/-- A section of a presheaf with a simply transitive `𝔾_m` action over `j : U ⟶ Y`
identifies the restricted presheaf with the points of the multiplicative group of `U`. -/
def localRepresentation {F : (Over Y)ᵒᵖ ⥤ Type (u + 1)}
    (A : PresheafTorsor.Action (Gm Y).toGrp F) {U : Scheme.{u}} (j : U ⟶ Y)
    (σ : F.obj (op (Over.mk j))) :
    ((Over.map j).op ⋙ F).RepresentableBy (Gm U).X where
  homEquiv {T} := (gmPointsTransfer j T).trans
    (orbitEquiv A (F.map (Over.homMk T.hom : (Over.map j).obj T ⟶ Over.mk j).op σ))
  homEquiv_comp {T' T} f x := by
    change A.act (gmPointsTransfer j T' (f ≫ x))
        (F.map (Over.homMk T'.hom : (Over.map j).obj T' ⟶ Over.mk j).op σ) =
      F.map ((Over.map j).map f).op (A.act (gmPointsTransfer j T x)
        (F.map (Over.homMk T.hom : (Over.map j).obj T ⟶ Over.mk j).op σ))
    rw [A.naturality, gmPointsTransfer_comp]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
    congr 3
    ext
    simp

instance surjective_gm (S : Scheme.{u}) : Surjective (Gm S).X.hom := by
  let s : Over.mk (𝟙 S) ⟶ (Gm S).X := 1
  have h : s.left ≫ (Gm S).X.hom = 𝟙 S := Over.w s
  have : Surjective (s.left ≫ (Gm S).X.hom) := by rw [h]; exact ⟨fun x => ⟨x, rfl⟩⟩
  exact Surjective.of_comp s.left (Gm S).X.hom

/-- The smooth affine local model given by a section over `j : U ⟶ Y`. -/
def localModel {F : (Over Y)ᵒᵖ ⥤ Type (u + 1)}
    (A : PresheafTorsor.Action (Gm Y).toGrp F) {U : Scheme.{u}} (j : U ⟶ Y)
    (σ : F.obj (op (Over.mk j))) :
    PresheafTorsor.SmoothAffineModel ((Over.map j).op ⋙ F) where
  scheme := (Gm U).X
  represents := localRepresentation A j σ
  affine := isAffineHom_gm U
  smooth := smooth_gm U
  surjective := surjective_gm U

end LocalModel

/-- A frame of a line bundle over one of its chosen trivializing opens. -/
def localFrame (L : PicardGroupoid Y) (y : Y) :
    (framePresheaf L).obj (op (Over.mk (L.of.trivializingOpen y).ι)) :=
  ULift.up ⟨LineBundle.pullbackTrivialIso (L.of.trivializingOpen y).ι ≪≫
    ObjectProperty.isoMk _ ((L.of.localTrivialization y).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (L.of.trivializingOpen y).ι).app L.of.obj)⟩

theorem isSheaf_framePresheaf (L : PicardGroupoid Y) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over Y) (framePresheaf L) := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_comp_uliftFunctor _ ((isSheaf_iff_isSheaf_of_type _ _).1
    (Pseudofunctor.IsPrestack.isSheaf Scheme.zariskiTopology _ _))

/-- The open cover by the chosen trivializing opens of a line bundle. -/
def trivCover (L : PicardGroupoid Y) : Y.OpenCover :=
  Y.openCoverOfIsOpenCover (fun y => L.of.trivializingOpen y) (by
    show iSup _ = ⊤
    rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, L.of.mem_trivializingOpen y⟩)

/-- The smooth affine scheme representing the frames of a line bundle. -/
def frameModel (L : PicardGroupoid Y) : PresheafTorsor.SmoothAffineModel (framePresheaf L) :=
  PresheafTorsor.SmoothAffineModel.zariskiGlue (isSheaf_framePresheaf L) (trivCover L)
    (fun y => localModel (frameAction L) ((trivCover L).f y) (localFrame L y))

instance (L : PicardGroupoid Y) : Flat (frameModel L).scheme.hom := by
  have := (frameModel L).smooth
  infer_instance

instance (L : PicardGroupoid Y) : LocallyOfFinitePresentation (frameModel L).scheme.hom := by
  have := (frameModel L).smooth
  infer_instance

instance (L : PicardGroupoid Y) : Surjective (frameModel L).scheme.hom :=
  (frameModel L).surjective

/-- The torsor of frames of a line bundle. -/
def frameTorsor (L : PicardGroupoid Y) : GmTorsor Y :=
  (frameAction L).realize (frameModel L).represents

/-- The representation of frames by the frame torsor. -/
abbrev frameRep (L : PicardGroupoid Y) : (framePresheaf L).RepresentableBy (frameTorsor L).X :=
  (frameModel L).represents

/-- Points of the frame torsor are frames. -/
def frameEquiv (L : PicardGroupoid Y) (T : Over Y) :
    (T ⟶ (frameTorsor L).X) ≃
      ((PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
        (PicardGroupoid.pullback T.hom).obj L) :=
  (frameRep L).homEquiv.trans Equiv.ulift

lemma frameEquiv_comp (L : PicardGroupoid Y) {T U : Over Y} (i : U ⟶ T)
    (p : T ⟶ (frameTorsor L).X) :
    frameEquiv L U (i ≫ p) = (PicardGroupoid.pseudofunctor.presheafHom
      (Core.mk (LineBundle.trivial Y)) L).map i.op (frameEquiv L T p) :=
  congrArg ULift.down ((frameRep L).homEquiv_comp i p)

lemma frameEquiv_smul (L : PicardGroupoid Y) (T : Over Y) (g : T ⟶ (Gm Y).X)
    (p : T ⟶ (frameTorsor L).X) :
    frameEquiv L T (g • p) = PicardGroupoid.unitHomEquiv
      ((LineBundle.pullback T.hom).obj (LineBundle.trivial Y)) (Gm.pointsEquiv Y T g) ≫
        frameEquiv L T p :=
  congrArg ULift.down ((frameAction L).realize_smul (frameRep L) g p)

section Realize

variable {S : Scheme.{u}} {G : GroupScheme S} {F F' : (Over S)ᵒᵖ ⥤ Type (u + 1)}
  {X X' : Over S} (R : F.RepresentableBy X) (R' : F'.RepresentableBy X')

/-- The scheme map induced by a natural transformation of represented presheaves. -/
def representedMap (nt : F ⟶ F') : X ⟶ X' :=
  R'.homEquiv.symm (nt.app (op X) (R.homEquiv (𝟙 X)))

lemma representedMap_spec (nt : F ⟶ F') {T : Over S} (p : T ⟶ X) :
    R'.homEquiv (p ≫ representedMap R R' nt) = nt.app (op T) (R.homEquiv p) := by
  rw [R'.homEquiv_comp, representedMap, Equiv.apply_symm_apply, ← NatTrans.naturality_apply,
    ← R.homEquiv_comp, Category.comp_id]

variable {A : PresheafTorsor.Action G F} {B : PresheafTorsor.Action G F'}
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [Surjective X.hom]
  [Flat X'.hom] [LocallyOfFinitePresentation X'.hom] [Surjective X'.hom]

/-- An equivariant natural transformation of represented presheaf actions gives an arrow
of the realized torsors. -/
def realizeHom (nt : PresheafTorsor.ActionMap A B) : A.realize R ⟶ B.realize R' :=
  FppfTorsor.EquivariantMap.toHom (P := A.realize R) (Q := B.realize R')
    ⟨representedMap R R' nt.hom, fun {Z} g x => R'.homEquiv.injective <|
      (representedMap_spec R R' nt.hom (g • x)).trans <|
      (congrArg (fun y => nt.hom.app (op Z) y) (A.realize_smul R g x)).trans <|
      (nt.equivariant g (R.homEquiv x)).trans <|
      (congrArg (B.act g) (representedMap_spec R R' nt.hom x).symm).trans
      (B.realize_smul R' g (x ≫ representedMap R R' nt.hom)).symm⟩

lemma realizeHom_spec (nt : PresheafTorsor.ActionMap A B) {T : Over S} (p : T ⟶ X) :
    R'.homEquiv (p ≫ (realizeHom R R' nt).iso.hom) = nt.hom.app (op T) (R.homEquiv p) :=
  representedMap_spec R R' nt.hom p

lemma realize_hom_ext {a b : A.realize R ⟶ B.realize R'}
    (h : R'.homEquiv (𝟙 X ≫ a.iso.hom) = R'.homEquiv (𝟙 X ≫ b.iso.hom)) : a = b := by
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  simpa using R'.homEquiv.injective h

lemma realizeHom_id (nt : PresheafTorsor.ActionMap A A)
    (h : ∀ (T : (Over S)ᵒᵖ) (x : F.obj T), nt.hom.app T x = x) :
    realizeHom R R nt = 𝟙 _ :=
  realize_hom_ext R R <| (realizeHom_spec R R nt (𝟙 X)).trans <| (h _ _).trans <|
    congrArg R.homEquiv (Category.comp_id (𝟙 X)).symm

lemma realizeHom_comp {F'' : (Over S)ᵒᵖ ⥤ Type (u + 1)} {X'' : Over S}
    (R'' : F''.RepresentableBy X'') {C : PresheafTorsor.Action G F''}
    [Flat X''.hom] [LocallyOfFinitePresentation X''.hom] [Surjective X''.hom]
    (nt : PresheafTorsor.ActionMap A B) (nt' : PresheafTorsor.ActionMap B C)
    (nt'' : PresheafTorsor.ActionMap A C)
    (h : ∀ (T : (Over S)ᵒᵖ) (x : F.obj T), nt''.hom.app T x = nt'.hom.app T (nt.hom.app T x)) :
    realizeHom R R'' nt'' = realizeHom R R' nt ≫ realizeHom R' R'' nt' :=
  realize_hom_ext R R'' <| (realizeHom_spec R R'' nt'' (𝟙 X)).trans <| (h _ _).trans <|
    (congrArg (nt'.hom.app (op X)) (realizeHom_spec R R' nt (𝟙 X)).symm).trans <|
    (realizeHom_spec R' R'' nt' (𝟙 X ≫ (realizeHom R R' nt).iso.hom)).symm.trans <|
    congrArg R''.homEquiv (Category.assoc _ _ _)

end Realize

/-- Composition of frames with a map of line bundles. -/
def postcomp {L M : PicardGroupoid Y} (v : L ⟶ M) : framePresheaf L ⟶ framePresheaf M where
  app T := ↾fun x => ULift.up (x.down ≫ (PicardGroupoid.pullback T.unop.hom).map v)
  naturality T₁ T₂ t := by
    ext x
    apply ULift.ext
    exact ((pullHom_comp (F := PicardGroupoid.pseudofunctor) x.down
      ((PicardGroupoid.pseudofunctor.map T₁.unop.hom.op.toLoc).toFunctor.map v)
      t.unop.left T₂.unop.hom T₂.unop.hom T₂.unop.hom (Over.w t.unop) (Over.w t.unop)
      (Over.w t.unop)).trans (congrArg (fun k => _ ≫ k)
        (pullHom_map (F := PicardGroupoid.pseudofunctor) v T₁.unop.hom t.unop.left
          T₂.unop.hom (Over.w t.unop)))).symm

/-- Composition with a map of line bundles is equivariant for scalars. -/
def postAction {L M : PicardGroupoid Y} (v : L ⟶ M) :
    PresheafTorsor.ActionMap (frameAction L) (frameAction M) where
  hom := postcomp v
  equivariant g x := by
    apply ULift.ext
    exact Category.assoc _ _ _

/-- The functor taking a line bundle to its torsor of frames. -/
def frameFunctor (Y : Scheme.{u}) : PicardGroupoid Y ⥤ GmTorsor Y where
  obj L := frameTorsor L
  map {L M} v := realizeHom (frameRep L) (frameRep M) (postAction v)
  map_id L := realizeHom_id (frameRep L) (postAction (𝟙 L)) fun T x =>
    ULift.ext <| (congrArg (fun k => x.down ≫ k)
      (CategoryTheory.Functor.map_id (PicardGroupoid.pullback T.unop.hom) L)).trans
      (Category.comp_id x.down)
  map_comp {L M N} v w := realizeHom_comp (frameRep L) (frameRep M) (frameRep N)
    (postAction v) (postAction w) (postAction (v ≫ w)) fun T x =>
    ULift.ext <| (congrArg (fun k => x.down ≫ k)
      (CategoryTheory.Functor.map_comp (PicardGroupoid.pullback T.unop.hom) v w)).trans
      (Category.assoc _ _ _).symm

lemma frameEquiv_map {L M : PicardGroupoid Y} (v : L ⟶ M) (T : Over Y)
    (p : T ⟶ (frameTorsor L).X) :
    frameEquiv M T (p ≫ ((frameFunctor Y).map v).iso.hom) =
      frameEquiv L T p ≫ (PicardGroupoid.pullback T.hom).map v :=
  congrArg ULift.down (realizeHom_spec (frameRep L) (frameRep M) (postAction v) p)

end Langlands.Ngo.Hitchin.GmFrame

import Langlands.Ngo.Hitchin.GmFrameEquivalence

/-! # Every multiplicative torsor is a frame torsor -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin.GmFrame

variable {Y : Scheme.{u}} (P : GmTorsor Y)

section Diff

/-- The unit carrying the second of two points of a torsor over a test scheme to the first. -/
def diffUnit {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f₁ f₂ : Y' ⟶ P.X.left) (h₁ : f₁ ≫ P.X.hom = q)
    (h₂ : f₂ ≫ P.X.hom = q) : Γ(Y', ⊤)ˣ :=
  Gm.pointsEquiv Y (Over.mk q)
    (torsorDiff P.isIso_leftSMul (Over.homMk f₂ h₂ : Over.mk q ⟶ P.X) (Over.homMk f₁ h₁))

lemma diffUnit_self {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f : Y' ⟶ P.X.left) (h : f ≫ P.X.hom = q) :
    diffUnit P q f f h h = 1 := by
  rw [diffUnit, torsorDiff_self, map_one]

lemma diffUnit_mul {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f₁ f₂ f₃ : Y' ⟶ P.X.left)
    (h₁ : f₁ ≫ P.X.hom = q) (h₂ : f₂ ≫ P.X.hom = q) (h₃ : f₃ ≫ P.X.hom = q) :
    diffUnit P q f₁ f₂ h₁ h₂ * diffUnit P q f₂ f₃ h₂ h₃ = diffUnit P q f₁ f₃ h₁ h₃ := by
  rw [diffUnit, diffUnit, diffUnit, ← Gm.pointsEquiv_mul, torsorDiff_mul]

lemma diffUnit_naturality {Y'' Y' : Scheme.{u}} (g : Y'' ⟶ Y') (q : Y' ⟶ Y) (q' : Y'' ⟶ Y)
    (f₁ f₂ : Y' ⟶ P.X.left) (h₁ : f₁ ≫ P.X.hom = q) (h₂ : f₂ ≫ P.X.hom = q)
    (gf₁ gf₂ : Y'' ⟶ P.X.left) (h₁' : gf₁ ≫ P.X.hom = q') (h₂' : gf₂ ≫ P.X.hom = q')
    (hq : g ≫ q = q') (hg₁ : g ≫ f₁ = gf₁) (hg₂ : g ≫ f₂ = gf₂) :
    diffUnit P q' gf₁ gf₂ h₁' h₂' =
      Units.map g.appTop.hom.toMonoidHom (diffUnit P q f₁ f₂ h₁ h₂) := by
  subst hq hg₁ hg₂
  have e : ∀ (f : Y' ⟶ P.X.left) (h : f ≫ P.X.hom = q) (h' : (g ≫ f) ≫ P.X.hom = g ≫ q),
      (Over.homMk (g ≫ f) h' : Over.mk (g ≫ q) ⟶ P.X) =
        (Over.homMk g : Over.mk (g ≫ q) ⟶ Over.mk q) ≫ Over.homMk f h := fun _ _ _ => by
    ext; rfl
  rw [diffUnit, diffUnit, e f₁ h₁, e f₂ h₂, torsorDiff_comp, Gm.pointsEquiv_naturality]
  rfl

lemma diffUnit_smul {Z : Over Y} (g : Z ⟶ (Gm Y).X) (x : Z ⟶ P.X) :
    diffUnit P Z.hom (g • x).left x.left (Over.w (g • x)) (Over.w x) = Gm.pointsEquiv Y Z g := by
  change Gm.pointsEquiv Y Z (torsorDiff P.isIso_leftSMul x (g • x)) = _
  rw [← eq_torsorDiff P.isIso_leftSMul rfl]

end Diff

section Descent

/-- The pullback of the trivial line along the structure map of a torsor. -/
abbrev trivOver : PicardGroupoid.pseudofunctor.obj (.mk (op P.X.left)) :=
  (PicardGroupoid.pseudofunctor.map P.X.hom.op.toLoc).toFunctor.obj
    (Core.mk (LineBundle.trivial Y))

/-- The scalar automorphism of the pullback of the trivial line along a map to a torsor. -/
abbrev unitAut {Y' : Scheme.{u}} (f : Y' ⟶ P.X.left) (r : Γ(Y', ⊤)ˣ) :
    (PicardGroupoid.pseudofunctor.map f.op.toLoc).toFunctor.obj (trivOver P) ⟶
      (PicardGroupoid.pseudofunctor.map f.op.toLoc).toFunctor.obj (trivOver P) :=
  PicardGroupoid.unitHomEquiv
    ((LineBundle.pullback f).obj ((LineBundle.pullback P.X.hom).obj (LineBundle.trivial Y))) r

@[reassoc]
lemma unitAut_comm {Y' : Scheme.{u}} (f₂ f₃ : Y' ⟶ P.X.left)
    (φ : (PicardGroupoid.pseudofunctor.map f₂.op.toLoc).toFunctor.obj (trivOver P) ⟶
      (PicardGroupoid.pseudofunctor.map f₃.op.toLoc).toFunctor.obj (trivOver P))
    (r : Γ(Y', ⊤)ˣ) : unitAut P f₂ r ≫ φ = φ ≫ unitAut P f₃ r :=
  unitHomEquiv_comm φ r

lemma unitAut_one {Y' : Scheme.{u}} (f : Y' ⟶ P.X.left) : unitAut P f 1 = 𝟙 _ :=
  unitHomEquiv_one _

lemma unitAut_mul {Y' : Scheme.{u}} (f : Y' ⟶ P.X.left) (a b : Γ(Y', ⊤)ˣ) :
    unitAut P f a ≫ unitAut P f b = unitAut P f (b * a) :=
  (unitHomEquiv_mul _ b a).symm

lemma unitAut_pullHom {Y'' Y' : Scheme.{u}} (f : Y' ⟶ P.X.left) (g : Y'' ⟶ Y')
    (gf : Y'' ⟶ P.X.left) (h : g ≫ f = gf) (r : Γ(Y', ⊤)ˣ) :
    pullHom (F := PicardGroupoid.pseudofunctor) (unitAut P f r) g gf gf h h =
      unitAut P gf (Units.map g.appTop.hom.toMonoidHom r) :=
  PicardGroupoid.pullHom_unitHomEquiv _ f g gf h r

/-- The twist of the gluing arrows of the trivial line over a torsor: the scalar given by
the difference of the two points. -/
abbrev twist : ∀ ⦃Y' : Scheme.{u}⦄ (q : Y' ⟶ Y) (f₁ f₂ : Y' ⟶ P.X.left),
    f₁ ≫ P.X.hom = q → f₂ ≫ P.X.hom = q →
    ((PicardGroupoid.pseudofunctor.map f₂.op.toLoc).toFunctor.obj (trivOver P) ⟶
      (PicardGroupoid.pseudofunctor.map f₂.op.toLoc).toFunctor.obj (trivOver P)) :=
  fun _ q f₁ f₂ h₁ h₂ => unitAut P f₂ (diffUnit P q f₁ f₂ h₁ h₂)

lemma twist_pullHom ⦃Y'' Y' : Scheme.{u}⦄ (g : Y'' ⟶ Y') (q : Y' ⟶ Y) (q' : Y'' ⟶ Y)
    (hq : g ≫ q = q') (f₁ f₂ : Y' ⟶ P.X.left) (h₁ : f₁ ≫ P.X.hom = q) (h₂ : f₂ ≫ P.X.hom = q)
    (gf₁ gf₂ : Y'' ⟶ P.X.left) (hg₁ : g ≫ f₁ = gf₁) (hg₂ : g ≫ f₂ = gf₂)
    (h₁' : gf₁ ≫ P.X.hom = q') (h₂' : gf₂ ≫ P.X.hom = q') :
    pullHom (F := PicardGroupoid.pseudofunctor) (twist P q f₁ f₂ h₁ h₂) g gf₂ gf₂ hg₂ hg₂ =
      twist P q' gf₁ gf₂ h₁' h₂' :=
  (unitAut_pullHom P f₂ g gf₂ hg₂ _).trans (congrArg (unitAut P gf₂)
    (diffUnit_naturality P g q q' f₁ f₂ h₁ h₂ gf₁ gf₂ h₁' h₂' hq hg₁ hg₂).symm)

lemma twist_self ⦃Y' : Scheme.{u}⦄ (q : Y' ⟶ Y) (f : Y' ⟶ P.X.left) (h : f ≫ P.X.hom = q) :
    twist P q f f h h = 𝟙 _ :=
  (congrArg (unitAut P f) (diffUnit_self P q f h)).trans (unitAut_one P f)

lemma twist_comp ⦃Y' : Scheme.{u}⦄ (q : Y' ⟶ Y) (f₁ f₂ f₃ : Y' ⟶ P.X.left)
    (h₁ : f₁ ≫ P.X.hom = q) (h₂ : f₂ ≫ P.X.hom = q) (h₃ : f₃ ≫ P.X.hom = q) :
    twist P q f₁ f₂ h₁ h₂ ≫ canonicalHom (F := PicardGroupoid.pseudofunctor) P.X.hom
        (Core.mk (LineBundle.trivial Y)) q f₂ f₃ h₂ h₃ ≫ twist P q f₂ f₃ h₂ h₃ =
      canonicalHom (F := PicardGroupoid.pseudofunctor) P.X.hom
        (Core.mk (LineBundle.trivial Y)) q f₂ f₃ h₂ h₃ ≫ twist P q f₁ f₃ h₁ h₃ := by
  rw [twist, twist, twist, unitAut_comm_assoc, unitAut_mul,
    mul_comm (diffUnit P q f₂ f₃ h₂ h₃), diffUnit_mul]

/-- The trivial line over a torsor with the descent datum twisted by the torsor's
difference units. -/
def descentData : PicardGroupoid.pseudofunctor.DescentData (fun _ : Unit => P.X.hom) :=
  twistedDescentData P.X.hom (Core.mk (LineBundle.trivial Y)) (twist P) (twist_pullHom P)
    (twist_self P) (twist_comp P)

instance : (PicardGroupoid.pseudofunctor.toDescentData
    (fun _ : Unit => P.X.hom)).IsEquivalence :=
  PicardGroupoid.pseudofunctor.isEquivalence_toDescentData (J := Scheme.fpqcTopology) _
    (ofArrows_mem_fpqc P.X.hom)

/-- The line bundle obtained by descending the twisted trivial line over a torsor. -/
def descendedLine : PicardGroupoid Y :=
  (PicardGroupoid.pseudofunctor.toDescentData (fun _ : Unit => P.X.hom)).objPreimage
    (descentData P)

/-- The descended line bundle realizes the twisted descent datum. -/
def descendedIso : (PicardGroupoid.pseudofunctor.toDescentData (fun _ : Unit => P.X.hom)).obj
    (descendedLine P) ≅ descentData P :=
  (PicardGroupoid.pseudofunctor.toDescentData (fun _ : Unit => P.X.hom)).objObjPreimageIso
    (descentData P)

/-- The tautological frame of the descended line bundle over the torsor. -/
def descendedFrame : trivOver P ⟶
    (PicardGroupoid.pseudofunctor.map P.X.hom.op.toLoc).toFunctor.obj (descendedLine P) :=
  (descendedIso P).inv.hom ()

lemma descendedFrame_smul {Z : Over Y} (g : Z ⟶ (Gm Y).X) (x : Z ⟶ P.X) :
    pullHom (F := PicardGroupoid.pseudofunctor) (descendedFrame P) (g • x).left Z.hom Z.hom
        (Over.w (g • x)) (Over.w (g • x)) =
      scalar Z g ≫ pullHom (F := PicardGroupoid.pseudofunctor) (descendedFrame P) x.left
        Z.hom Z.hom (Over.w x) (Over.w x) := by
  have key := twisted_pullHom_eq (F := PicardGroupoid.pseudofunctor) P.X.hom
    (Core.mk (LineBundle.trivial Y)) (twist P) (twist_pullHom P) (twist_self P) (twist_comp P)
    (descendedLine P) (descendedIso P) Z.hom (g • x).left x.left (Over.w (g • x)) (Over.w x)
    (PicardGroupoid.unitHomEquiv ((LineBundle.pullback Z.hom).obj (LineBundle.trivial Y))
      (diffUnit P Z.hom (g • x).left x.left (Over.w (g • x)) (Over.w x)))
    (unitHomEquiv_comm (L := (LineBundle.pullback Z.hom).obj (LineBundle.trivial Y))
      (M := (LineBundle.pullback x.left).obj
        ((LineBundle.pullback P.X.hom).obj (LineBundle.trivial Y))) _ _)
  rw [diffUnit_smul] at key
  exact key

/-- The map from a torsor to the frame torsor of its descended line bundle. -/
def toFrames : P.X ⟶ (frameTorsor (descendedLine P)).X :=
  (frameEquiv (descendedLine P) P.X).symm (descendedFrame P)

lemma toFrames_equivariant {Z : Over Y} (g : Z ⟶ (Gm Y).X) (x : Z ⟶ P.X) :
    (g • x) ≫ toFrames P = g • (x ≫ toFrames P) := by
  apply (frameEquiv (descendedLine P) Z).injective
  rw [frameEquiv_smul, frameEquiv_comp, frameEquiv_comp, toFrames, Equiv.apply_symm_apply]
  exact descendedFrame_smul P g x

/-- The arrow from a torsor to the frame torsor of its descended line bundle. -/
def toFramesHom : P ⟶ frameTorsor (descendedLine P) :=
  FppfTorsor.EquivariantMap.toHom (P := P) (Q := frameTorsor (descendedLine P))
    ⟨toFrames P, toFrames_equivariant P⟩

end Descent

instance essSurj : (frameFunctor Y).EssSurj where
  mem_essImage P :=
    ⟨descendedLine P, ⟨((Groupoid.isoEquivHom _ _).symm (toFramesHom P)).symm⟩⟩

end Langlands.Ngo.Hitchin.GmFrame

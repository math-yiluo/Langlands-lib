import Langlands.Endoscopy.Weighted.OpenFrameEquivalence
import Langlands.Endoscopy.Weighted.FramedTestTransport

/-! # Reading open frames as restrictions to individual discs -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000

namespace FramedTorsor
open DiscLoop
section
variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {H L : GroupScheme (discSpec A).left} (d : H ≅ discGroup G A)
local notation "U₀" => Over.mk (Over.Hom.left (puncture A))
local notation "T₀" => FramedTorsor H U₀

/-- The Grassmannian class with the specified group coordinates. -/
def toGrassmannian : Classes H U₀ → Grassmannian G A :=
  Quotient.lift (fun P : T₀ => Quotient.mk _ (framed d P.torsor P.frame)) (by
    intro P Q h
    obtain ⟨v⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp h
    exact framed_eq d v.torsorMap v.comm)

theorem toGrassmannian_bijective : Function.Bijective (toGrassmannian d) := by
  constructor
  · intro p q hp
    obtain ⟨P,rfl⟩ := cls_surjective p
    obtain ⟨Q,rfl⟩ := cls_surjective q
    obtain ⟨v,hv⟩ := (framed_eq_iff d (P := P.torsor) (Q := Q.torsor) P.frame Q.frame).mp hp
    exact cls_eq ⟨v,hv⟩
  · intro p
    obtain ⟨P,rfl⟩ := Quotient.exists_rep p
    exact ⟨(⟨P.P.changeGroup d.symm, P.frame⟩ : T₀).cls, framed_cancel d P⟩

/-- Identify framed classes on the disc with Grassmannian points. -/
def discEquiv : Classes H U₀ ≃ Grassmannian G A :=
  Equiv.ofBijective _ (toGrassmannian_bijective d)

theorem discEquiv_cls (P : T₀) :
    discEquiv d P.cls = Quotient.mk _ (framed d P.torsor P.frame) := rfl

theorem discEquiv_mul [IsCommMonObj H.X] [IsAffineHom H.X.hom]
    [IsCommMonObj G.X] [IsAffineHom G.X.hom] (p q : Classes H U₀) :
    discEquiv d (p * q) = Loop.Picard.mul twistedTorsorStatement (discEquiv d p) (discEquiv d q) := by
  obtain ⟨P,rfl⟩ := cls_surjective p
  obtain ⟨Q,rfl⟩ := cls_surjective q
  exact (Loop.Picard.mul_mk twistedTorsorStatement (framed d P.torsor P.frame)
    (framed d Q.torsor Q.frame) ((P.contraction Q).changeGroup d)).symm

theorem discEquiv_changeGroup (e : H ≅ L) (P : FppfTorsor H) (v : U₀ ⟶ P.X) :
    discEquiv (e.symm ≪≫ d) (⟨P.changeGroup e,v⟩ : FramedTorsor L U₀).cls =
      Quotient.mk _ (framed d P v) := by
  have h : e ≪≫ e.symm ≪≫ d = d := by simp
  rw [discEquiv_cls]
  refine Eq.trans (b := Quotient.mk _ (framed (e ≪≫ e.symm ≪≫ d) P v)) ?_ ?_
  · exact Quotient.sound (show (framed (e.symm ≪≫ d) (P.changeGroup e) v).Rel
      (framed (e ≪≫ e.symm ≪≫ d) P v) from
      ⟨P.changeGroupTrans e (e.symm ≪≫ d), Category.comp_id _⟩)
  · rw [h]
end

section
variable {S : Scheme.{u}} (G : GroupScheme S) {V W : Over S}
  {U : Over V.left} {D : Over W.left}
  (f : W ⟶ V) (i : D.left ⟶ U.left) (hi : i ≫ U.hom = D.hom ≫ f.left)
  (r : V ⟶ V) (j : U.left ⟶ U.left) (hj : j ≫ U.hom = U.hom ≫ r.left)
  (s : W ⟶ W) (l : D.left ⟶ D.left) (hl : l ≫ D.hom = D.hom ≫ s.left)

theorem restrictClasses_square (hf : f ≫ r = s ≫ f) (h : i ≫ j = l ≫ i)
    (p : Classes ((GroupScheme.baseChange V.hom).obj G) U) :
    restrictClasses G f i hi (restrictClasses G r j hj p) =
      restrictClasses G s l hl (restrictClasses G f i hi p) := by
  obtain ⟨P,rfl⟩ := cls_surjective p
  refine (cls_eq (restrictComp G f i hi r j hj P)).trans (Eq.trans ?_
    (cls_eq (restrictComp G s l hl f i hi P)).symm)
  congr 2
end
end FramedTorsor
namespace DiscProduct
open FramedTorsor FamilyDisc DiscLoop

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  {C : Over X.left} (a : Parameter X C (test R)) (J : CommGroupScheme C.left) (x : s)
local notation "d₀" => FamilyDisc.discMap X x R (δ x)
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "V₀" => Over.mk a.left
local notation "A₀" => selfTest (CommRingCat.of (atPoint X x R))

/-- The disc as a test for the group on the coefficient scheme. -/
abbrev discOverParameter : Over C.left := Over.mk (d₀ ≫ a.left)

/-- Map from the disc test to the full curve test. -/
abbrev discToParameterCurve : discOverParameter X R s δ a x ⟶ V₀ :=
  Over.homMk d₀ rfl

/-- The framing scheme for the disc test. -/
abbrev discPuncture : Over (discOverParameter X R s δ a x).left :=
  Over.mk (puncture (atPoint X x R)).left

local notation "D₀" => discOverParameter X R s δ a x
local notation "W₀" => discPuncture X R s δ a x
local notation "f₀" => discToParameterCurve X R s δ a x
local notation "K₀" => Functor.obj (baseChange (d₀ ≫ a.left)) J.toGrp
local notation "L₀" => Grassmannian (k := CommRingCat.of (atPoint X x R)) (Functor.obj (baseChange d₀) H₀) A₀

/-- Direct pullback of the centralizer and the successive pullbacks in the
Grassmannian give the same local coordinates. -/
def discLabelEquiv : Classes K₀ W₀ ≃ L₀ :=
  discEquiv (A := A₀) ((groupComparison J.toGrp f₀).symm ≪≫
    (Descent.pullbackComparison d₀ (discSpec A₀).hom d₀ (selfTest_comp (k := CommRingCat.of (atPoint X x R)) d₀) H₀).symm)

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
local notation "U₀" => away X R s hs
local notation "i₀" => punctureOpen X R s δ hs x
local notation "j₀" => punctureIn X R s δ x

theorem punctureOpen_square : (i₀).left ≫ (U₀).hom = (W₀).hom ≫ (f₀).left :=
  Over.w (i₀)

local notation "w₀" => punctureOpen_square X R s δ a x hs

/-- Pull back a class framed on the open to a class framed on one puncture. -/
def discRestriction : Classes H₀ U₀ → Classes K₀ W₀ :=
  @restrictClasses _ J.toGrp D₀ V₀ W₀ U₀ f₀ (i₀).left w₀

local notation "r₀" => discRestriction X R s δ a J x hs
local notation "e₀" => discLabelEquiv X R s δ a J x

theorem discLabelEquiv_restriction (B : FramedTorsor H₀ U₀) :
    (e₀) ((r₀) B.cls) = discFrameClass X R s δ a B.torsor x (i₀ ≫ B.frame) := by
  let v := discFramePoint B.torsor j₀ (i₀ ≫ B.frame)
  let T := @restrictObj _ J.toGrp D₀ V₀ W₀ U₀ f₀ (i₀).left w₀ B
  have hv : T.frame = v := by
    apply frame_ext J.toGrp f₀ (P := B.torsor)
    rw [show T.frame.left ≫ FppfTorsor.projection J.toGrp f₀ B.torsor =
      (i₀).left ≫ B.frame.left from restrictObj_projection J.toGrp f₀ _ w₀ B]
    exact (pullback.lift_fst _ _ _).symm
  change (e₀) (⟨T.torsor,T.frame⟩ : FramedTorsor K₀ W₀).cls = _
  rw [hv]
  exact discEquiv_changeGroup (A := A₀)
    (Descent.pullbackComparison d₀ (discSpec A₀).hom d₀ (selfTest_comp (k := CommRingCat.of (atPoint X x R)) d₀) H₀).symm
    (groupComparison J.toGrp f₀) (B.torsor.pullback d₀) v

variable {J} {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
local instance : CommGroup (LoopPicard X R s δ a J) := loopGroup (J := J) X R s δ a

theorem openFrameEquivalence_disc (t : Classes H₀ U₀) :
    openFrameEquivalence X R s δ hs a χ h P E q O t x = (e₀) ((r₀) t) := by
  obtain ⟨B, rfl⟩ := cls_surjective t
  rw [openFrameEquivalence_apply, frameLoops_apply, discLabelEquiv_restriction]

end DiscProduct

end Langlands.Ngo.Hitchin

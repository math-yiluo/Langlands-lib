import Langlands.Endoscopy.Weighted.MarkedOpenSection
import Langlands.Ngo.Hitchin.PicardFrameProduct
import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor

/-! # Multiplicative classification of Picard modifications by open frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc FramedTorsor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 10000
variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

local notation "U₀" => away X R s hs
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "L₀" => LoopPicard X R s δ a J
local notation "g₀" => loopGlue X R s δ hs a χ h P E q O
local notation "l₀" => frameLoops X R s δ hs a χ h P E q O
local notation "T₀" => FramedTorsor H₀ U₀
local notation "C₀" => Classes H₀ U₀
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
local instance : CommGroup L₀ := loopGroup (J := J) X R s δ a

omit [PerfectField k] [IsSeparated X.hom] in
private theorem extendCoordinates :
    ∃ d : ∀ x : X.left, Coordinate X x, (fun x : s => d x.val) = δ := by
  classical
  refine ⟨fun x => if h : x ∈ s then δ ⟨x,h⟩ else (coordinate_nonempty X x).some, ?_⟩
  funext x
  exact dite_eq_left x.property

theorem frameLoops_mul {B F : Picard X J a} (T : ContractedProduct B F)
    (v : U₀ ⟶ B.X) (w : U₀ ⟶ F.X) :
    l₀ T.Q (lift v w ≫ T.q) = l₀ B v * l₀ F w := by
  obtain ⟨d, rfl⟩ := extendCoordinates X s δ
  funext x
  let _ := localLabelGroup X R d a J x.val
  change _ = (frameLoops X R s _ hs a χ h P E q O B v x : localLabel X R d a J x.val) *
    frameLoops X R s _ hs a χ h P E q O F w x
  rw [frameLoops_apply, frameLoops_apply, frameLoops_apply, comp_lift_assoc]
  exact discFrameClass_product X R s d a T x _ _

theorem frameLoops_cls_iff (B F : T₀) :
    l₀ B.torsor B.frame = l₀ F.torsor F.frame ↔ B.cls = F.cls := by
  rw [frameLoops_eq_iff, cls_eq_iff]
  exact ⟨fun ⟨f,hf⟩ => ⟨⟨f,hf⟩⟩, fun ⟨f⟩ => ⟨f.torsorMap, f.comm⟩⟩

/-- Read off the local classes from a torsor trivialized on the open complement. -/
def openFrameLabels : C₀ → L₀ :=
  Quotient.lift (fun B : T₀ => l₀ B.torsor B.frame)
    (fun B F e => (frameLoops_cls_iff X R s δ hs a χ h P E q O B F).mpr (Quotient.sound e))

local notation "b₀" => openFrameLabels X R s δ hs a χ h P E q O

theorem openFrameLabels_bijective : Function.Bijective (b₀) := by
  constructor
  · intro t u
    obtain ⟨B,rfl⟩ := cls_surjective t
    obtain ⟨F,rfl⟩ := cls_surjective u
    exact (frameLoops_cls_iff X R s δ hs a χ h P E q O B F).mp
  · intro z
    refine ⟨(⟨g₀ z, loopOpenSection X R s δ hs a χ h P E q O z⟩ : T₀).cls, ?_⟩
    exact frameLoops_openSection X R s δ hs a χ h P E q O z

/-- Contracted product in open frames is componentwise multiplication in the local groups. -/
def openFrameEquivalence : C₀ ≃* L₀ where
  toEquiv := Equiv.ofBijective b₀ (openFrameLabels_bijective X R s δ hs a χ h P E q O)
  map_mul' t u := by
    obtain ⟨B,rfl⟩ := cls_surjective t
    obtain ⟨F,rfl⟩ := cls_surjective u
    exact frameLoops_mul X R s δ hs a χ h P E q O (B.contraction F) B.frame F.frame

local notation "c₀" => openFrameEquivalence X R s δ hs a χ h P E q O

theorem openFrameEquivalence_apply (B : T₀) : (c₀) B.cls = l₀ B.torsor B.frame := rfl

theorem openFrameEquivalence_symm (z : L₀) : (c₀).symm z =
    (⟨g₀ z, loopOpenSection X R s δ hs a χ h P E q O z⟩ : T₀).cls := by
  apply (c₀).injective
  rw [MulEquiv.apply_symm_apply, openFrameEquivalence_apply]
  exact (frameLoops_openSection X R s δ hs a χ h P E q O z).symm

end Langlands.Ngo.Hitchin.DiscProduct

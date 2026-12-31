import Langlands.Endoscopy.Weighted.HiggsFrameTest
import Langlands.Endoscopy.Weighted.DiscLoopMark

/-! # Marked frame coordinates of the disc product -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 2600000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action


variable (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

local notation "m₀" => loopSpringerEquivalence X R s δ hs a χ h P E q O
local notation "l₀" => loopPicardEquivalence X R s δ hs a χ h P E q O
local notation "S₀" => LoopSpringer X R s δ a χ h P q O
local notation "s₀" => loopSmul X R s δ a χ h P E q O

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X R s hs).hom ≫ a.left) ⊆ rs)

local notation "F₀" => gerbeFrames X R s δ hs a χ h P E he hu hi
local notation "e₁" => torsors X R s δ hs a J
local notation "d₀" => pairFramesEquivalence X R s δ hs a χ h P

private local instance : IsGroupoid ((QuotientObject.pseudofunctor (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h)).obj (.mk (Opposite.op (away X R s hs)))) :=
  inferInstanceAs (IsGroupoid (QuotientObject.Fiber (familyGroup X G (test R))
    (HiggsFiber.fieldSpace a χ h) (away X R s hs)))
set_option maxRecDepth 10000

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "U₀" => away X R s hs
local notation "i₀" => Over.hom U₀
local notation "J₁" => Functor.obj (baseChange i₀) H₀
private local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
private local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
private local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
private local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ i₀
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
private local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) i₀))
private local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) i₀))

variable {W : Over (family X (test R)).left} (j : W ⟶ away X R s hs)
    (p : Over.mk j.left ⟶ ((HiggsFiber.restrictFixed (away X R s hs).hom a h).obj P).P.X)

local notation "v₀" => unitSection (J := J) X R s hs a
local notation "a₀" => HiggsFiber.fieldFrames (a := a) (χ := χ) (h := h) (openValue j p ≫ HiggsFiber.liftField P)

/-- The test on the complement of the modifying discs. -/
def gerbeFrameTest : FramedAction.FrameTest F₀ torsorDifference (fun R => W ⟶ R.X) a₀
    (torsorFrameTest W) :=
  higgsFrameTest (P := P) (E := E) j p (P.regularOver_of_band he.band hu hi)
    (FieldConjugacy.locallyRelated (HiggsFiber.fieldConjugacy_of_gerbe h he hu hi) _)
    (I := unit X R a J) v₀ he.band hu hi

/-- Torsor coordinates for the actual gluing of discrete Springer points,
using the point of the reference bundle on the complement. -/
def loopFrameCoordinates : TorsorCoordinates W H₀ a₀ s₀ :=
  FramedAction.FrameTest.coordinates (Y := Picard X J a) (T := HiggsFiber X a χ h)
    (Δ := torsorDifference) (D := fun R => W ⟶ R.X) (F := a₀) (test := torsorFrameTest W)
    (sm := s₀) e₁ d₀ (B := F₀) l₀ m₀
    (gerbe_loopSmul X R s δ hs a χ h P E q O he hu hi)
    (gerbeFrameTest X R s δ hs a χ h P E O he hu hi j p)

local notation "D₀" => loopFrameCoordinates X R s δ hs a χ h P E q O he hu hi j p

/-- The gluing with frame coordinates still covers the full Higgs fibre. -/
theorem loopFrameCoordinates_cover (ht : PunctureSections X R s δ a J)
    (Q : HiggsFiber X a χ h) : ∃ m B, Nonempty (Q ≅ (D₀).pair m B) :=
  (orbitPresentation X R s δ hs a χ h P E q O he hu hi ht).cover Q

/-- Forgetting the frame retains the original pair of the disc product. -/
theorem loopFrameCoordinates_pair (m : S₀) (B : Picard X J a) :
    (D₀).pair m B = (loopProductMap X R s δ hs a χ h P E q O).obj (m,B) := rfl

/-- The torsor in these coordinates is the ordinary loop gluing. -/
theorem loopFrameCoordinates_glue (z : LoopPicard X R s δ a J) :
    (D₀).glue z = loopGlue X R s δ hs a χ h P E q O z := rfl

/-- At the mark the section of the glued torsor is the one obtained
by transporting the unit section through the open gluing frame. -/
theorem loopFrameCoordinates_marked (x : test R ⟶ X) (i : markedTest X x ⟶ away X R s hs)
    (b₀ : Over.mk i.left ⟶ ((HiggsFiber.restrictFixed (away X R s hs).hom a h).obj P).P.X)
    (z : LoopPicard X R s δ a J) :
    let D := loopFrameCoordinates X R s δ hs a χ h P E q O he hu hi i b₀
    (⟨D.glue z,D.sectionAt z⟩ : rigidifiedPicard X J a x) =
      markedLoop X R s δ hs a χ h P E q O x i z := rfl

end Langlands.Ngo.Hitchin.DiscProduct

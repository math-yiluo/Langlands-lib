import Langlands.Endoscopy.Weighted.MarkedParameterTest
import Langlands.Endoscopy.Weighted.DiscFrameCoordinates
import Langlands.Endoscopy.Weighted.FreeSpringerUnit

/-! # The marked disc product and its gluing homomorphism -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LoopPresentation
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
attribute [local instance] TwistBaseChange.action

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  {A : Over (Spec (CommRingCat.of k))} {a : Parameter X C A} {x : A ⟶ X}
  {J : CommGroupScheme C.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (Y : RigidifiedRepresentation X J a x) (f : test R ⟶ A)
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X ((Over.pullback X.hom).map f ≫ a) χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ ((Over.pullback X.hom).map f ≫ a) χ h P) (O : V.left.Opens)
  {rs : C.left.Opens} (he : E.IsGerbePresentation O) (hu : χ.left ⁻¹ᵁ rs ≤ O)
  (hi : Set.range ((away X R s hs).hom ≫ ((Over.pullback X.hom).map f ≫ a).left) ⊆ rs)
  (ht : PunctureSections X R s δ ((Over.pullback X.hom).map f ≫ a) J)
  (j : markedTest X (f ≫ x) ⟶ away X R s hs)
  (p : Over.mk j.left ⟶ ((HiggsFiber.restrictFixed (away X R s hs).hom
    ((Over.pullback X.hom).map f ≫ a) h).obj P).P.X)
  (hr : DiscReferencesRegular X R s δ ((Over.pullback X.hom).map f ≫ a) χ h P q O)

local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local notation "L₀" => LoopPicard X R s δ c₀ J
local notation "S₀" => LoopSpringer X R s δ c₀ χ h P q O
local notation "Q₀" => Over.mk f.left ⟶ Y.group.X
local notation "act₀" => loopAction X R s δ c₀ χ h P E q O
local notation "F₀" => HiggsFiber.fieldFrames (a := c₀) (χ := χ) (h := h)
  (openValue j p ≫ HiggsFiber.liftField P)
local notation "D₀" => loopFrameCoordinates X R s δ hs c₀ χ h P E q O he hu hi j p
local notation "h₀" => loopFrameCoordinates_cover X R s δ hs c₀ χ h P E q O he hu hi j p ht

local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom (c₀).left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom (c₀).left))
local instance : CommGroup L₀ := loopGroup (J := J) X R s δ c₀

/-- The loop presentation marked by the representing group at the test. -/
def discMarking : ((D₀).presentation h₀).Marking F₀ (rigidifiedPicard X J c₀ (f ≫ x)) Q₀ :=
  markingAt Y f D₀ h₀

local notation "M₀" => discMarking X R s δ hs Y f χ h P E q O he hu hi ht j p

theorem discMarking_glue (z : L₀) : (M₀).glue z =
    framedPoint Y f (markedLoop X R s δ hs c₀ χ h P E q O (f ≫ x) j z) :=
  markingAt_glue Y f D₀ h₀ z

include hr in
theorem discMarking_mul (z w : L₀) : (M₀).glue (z * w) = (M₀).glue z * (M₀).glue w := by
  let _ := act₀
  exact markingAt_mul Y f D₀ h₀ (fun _ _ => rfl)
    (exists_free_loop X R s δ c₀ χ h P E q O he.band hr) z w

local notation "hm₀" => discMarking_mul X R s δ hs Y f χ h P E q O he hu hi ht j p hr

/-- Gluing local Picard modifications into the rigidified Picard group. -/
def markedLoopHom : L₀ →* Q₀ := (M₀).glueHom hm₀

local notation "g₀" => markedLoopHom X R s δ hs Y f χ h P E q O he hu hi ht j p hr

theorem markedLoopHom_apply (z : L₀) : (g₀) z =
    framedPoint Y f (markedLoop X R s δ hs c₀ χ h P E q O (f ≫ x) j z) :=
  discMarking_glue X R s δ hs Y f χ h P E q O he hu hi ht j p z

/-- Translation of framed Higgs classes by points of the rigidified Picard group. -/
@[instance_reducible] def markedAction : MulAction Q₀ (FramedClasses F₀) := by
  letI := act₀
  exact (M₀).action (fun _ _ => rfl) hm₀

local notation "a₀" => markedAction X R s δ hs Y f χ h P E q O he hu hi ht j p hr

theorem markedAction_pair (u : Q₀) (m : S₀) (v : Q₀) : letI := a₀
    u • (M₀).pair m v = (M₀).pair m (u * v) := by
  let _ := act₀
  exact (M₀).act_pair (fun _ _ => rfl) hm₀ u m v

/-- When the framed fibre is thin, the neutral slice presents the rigidified action. -/
theorem markedPresentation (thin : ∀ u v : (F₀).Elements, Subsingleton (u ⟶ v)) :
    letI := act₀
    letI := a₀
    ActionPresentation g₀ (fun m => (M₀).pair m 1) := by
  let _ := act₀
  exact (M₀).presentation (fun _ _ => rfl) hm₀ thin

end Langlands.Ngo.Hitchin.DiscProduct

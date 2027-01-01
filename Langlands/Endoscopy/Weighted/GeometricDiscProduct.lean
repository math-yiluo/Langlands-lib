import Langlands.Endoscopy.Weighted.DiscMarkedProduct
import Langlands.Endoscopy.Weighted.SplitPunctureSections
import Langlands.Endoscopy.Weighted.ToricCurveTest
import Langlands.Ngo.Hitchin.DiscDominance

/-! # The marked product on geometric points of a finite-field curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LoopPresentation
open Langlands.Endoscopy.Weighted.CurveFrame
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop HiggsFiber
open scoped HiggsPair
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
attribute [local instance] TwistBaseChange.action

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {O : V.left.Opens}

/-- A globally regular reference pair has regular fields in every disc frame. -/
theorem discReferencesRegular_of_global (R : CommAlgCat.{u} k) {a : Parameter X C (test R)}
    (P : HiggsFiber X a χ h) (q : ReferenceSections X R s δ a χ h P)
    (hr : Set.range (project χ a P.liftField).left ⊆ O) :
    DiscReferencesRegular X R s δ a χ h P q O := by
  intro i
  unfold originalField referenceField
  rw [TwistBaseChange.point_map]
  unfold project
  rw [Functor.map_comp, Category.assoc]
  rintro _ ⟨y,rfl⟩
  exact hr ⟨_,rfl⟩

variable [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  [GeometricallyConnected X.hom] {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] {T D : Over X.left} {π : T ⟶ C} {rs : C.left.Opens}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective D.hom] (H : RegularTorusChart rs π D J M)
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O)

local notation "R₀" => coeffs k

include he hu H in
theorem geometricMark_thin {a : Parameter X C (test R₀)} {x : test R₀ ⟶ X}
    (hi : Set.range ((away X R₀ s hs).hom ≫ a.left) ⊆ rs)
    (j : markedTest X x ⟶ away X R₀ s hs) (z : markedTest X x ⟶ fieldSpace a χ h)
    (v w : (fieldFrames (h := h) z).Elements) : Subsingleton (v ⟶ w) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyIntegral X.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  let t : (family X (test R₀)).left ⟶ Spec (.of (AlgebraicClosure k)) := projection X (test R₀)
  have : IsIntegral (family X (test R₀)).left := GeometricallyIntegral.isIntegral_of_subsingleton t
  have : Nonempty (markedTest X x).left := inferInstanceAs (Nonempty (Spec (.of (AlgebraicClosure k))))
  have : IsOpenImmersion (away X R₀ s hs).hom := inferInstanceAs
    (IsOpenImmersion ((family X (test R₀)).hom ⁻¹ᵁ (marks X s hs).compl).ι)
  exact fieldFrames_thin_of_chart H hi k t he.band hu j z v w

variable {A : Over (Spec (.of k))} {a : Parameter X C A} {x : A ⟶ X}
  (Y : RigidifiedRepresentation X J a x) (f : test (coeffs k) ⟶ A)
  [IsAffineHom χ.left]
  (P : HiggsFiber X ((Over.pullback X.hom).map f ≫ a) χ h)

local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "q₀" => closedPlaceReferenceSections X s δ hs c₀ χ h P

variable (hi : Set.range ((away X (coeffs k) s hs).hom ≫ ((Over.pullback X.hom).map f ≫ a).left) ⊆ rs)
  (j : markedTest X (f ≫ x) ⟶ away X (coeffs k) s hs)
  (p : Over.mk j.left ⟶ ((HiggsFiber.restrictFixed (away X (coeffs k) s hs).hom
    ((Over.pullback X.hom).map f ≫ a) h).obj P).P.X)
  (hr : Set.range (project χ ((Over.pullback X.hom).map f ≫ a) P.liftField).left ⊆ O)

local notation "ht₀" => closedPlacePunctureSections X s δ hs c₀ H hi
local notation "hr₀" => discReferencesRegular_of_global X s δ R₀ P q₀ hr
local notation "M₀" => discMarking X R₀ s δ hs Y f χ h P E q₀ O he hu hi ht₀ j p
local notation "L₀" => LoopPicard X R₀ s δ c₀ J
local notation "S₀" => LoopSpringer X R₀ s δ c₀ χ h P q₀ O
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local notation "F₀" => HiggsFiber.fieldFrames (a := c₀) (χ := χ) (h := h)
  (openValue j p ≫ HiggsFiber.liftField P)
local notation "act₀" => loopAction X R₀ s δ c₀ χ h P E q₀ O
local notation "a₀" => markedAction X R₀ s δ hs Y f χ h P E q₀ O he hu hi ht₀ j p hr₀
local notation "g₀" => markedLoopHom X R₀ s δ hs Y f χ h P E q₀ O he hu hi ht₀ j p hr₀

local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (pullback.snd J.X.hom (c₀).left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom (c₀).left))
local instance : CommGroup L₀ := loopGroup (J := J) X R₀ s δ c₀

/-- The neutral Picard slice in the framed geometric Higgs classes. -/
def geometricDiscPlace (m : S₀) : FramedClasses F₀ := (M₀).pair m 1

theorem geometricDiscPresentation :
    letI := act₀
    letI := a₀
    ActionPresentation g₀ (geometricDiscPlace X s δ hs H he hu Y f P hi j p) := by
  exact markedPresentation X R₀ s δ hs Y f χ h P E q₀ O he hu hi ht₀ j p hr₀
    (geometricMark_thin X s hs H he hu hi j (openValue j p ≫ P.liftField))

end Langlands.Ngo.Hitchin.DiscProduct

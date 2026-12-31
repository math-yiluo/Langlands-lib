import Langlands.Endoscopy.Weighted.DiscPrincipalLoop
import Langlands.Endoscopy.Weighted.ClosedDiscChart
import Langlands.Endoscopy.Weighted.CurveFrameGluing
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi

/-! # Adelic frame diagram at the closed points of a geometric curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace Filter
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.Endoscopy.Weighted

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [NoetherianSpace X.left] (δ : ∀ x : X.left, Coordinate X x)

local notation "R₀" => CommAlgCat.of k k
local notation "Y₀" => curve X R₀
local notation "X₀" => BranchSplitting.Closed X.left
local notation "f₀" => Over.hom (family X (test R₀))
local notation "d₀" => fun x : X.left => FamilyDisc.discMap X x R₀ (δ x)
local notation "B₀" => fun x : X.left => CommRingCat.of (atPoint X x R₀)

/-- Punctured overlaps in the geometric family, one per closed point. -/
def closedDiagram : FrameDiagram (Y₀) (X₀) where
  generic := genericTest X
  disc x := Over.mk (d₀ x)
  puncture x := arcPuncture (k := B₀ x) (d₀ x)
  field x := punctureGeneric X δ x x.property
  incl x := DiscLoop.inclusion (selfTest (B₀ x)) (d₀ x)

namespace closedDiagram
local notation "L₀" => closedDiagram X δ

private local instance : IsIso f₀ := by
  have : IsIso (test R₀).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))

private local instance : IsIntegral (Y₀) := IsIntegral.of_isIso (inv f₀)

theorem field_epi (x : X₀) : Epi ((L₀).field x) := by
  let _ := closedDiscField X x
  have : IsReduced (L₀).generic.left := inferInstanceAs (IsReduced (Spec (Y₀).functionField))
  have : Subsingleton (L₀).generic.left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (Y₀).functionField))
  obtain ⟨z⟩ : Nonempty ((L₀).puncture x).left :=
    inferInstanceAs (Nonempty (Spec (CommRingCat.of (LaurentSeries (atPoint X x R₀)))))
  have : Surjective ((L₀).field x).left := ⟨fun _ => ⟨z,Subsingleton.elim _ _⟩⟩
  exact Langlands.AlgebraicGeometry.SurjectiveReducedEpi.over_epi_of_surjective _

/-- The diagonal is determined even by a single restriction. -/
theorem diagonal_injective (H : GroupScheme (curve X (CommAlgCat.of k k))) :
    Function.Injective ((L₀).diagonal H) := by
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x,-,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  let y : X₀ := ⟨x,hx⟩
  have := field_epi X δ y
  intro p q e
  exact (cancel_epi ((L₀).field y)).mp (congrFun e y)

/-- Restrict a section on the complement of the marks to an unmarked disc. -/
def atUnmarked (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
    (x : X₀) (hx : x.val ∉ s) : (L₀).disc x ⟶ away X R₀ s hs :=
  discAway X R₀ s hs {x.val} (fun y => δ y) ⟨x.val,by simp⟩ hx

theorem cofinite_extension {Z : Over (curve X (CommAlgCat.of k k))} [LocallyOfFiniteType Z.hom]
    (p : (L₀).generic ⟶ Z) : ∀ᶠ x in cofinite,
      ∃ q : (L₀).disc x ⟶ Z, (L₀).incl x ≫ q = (L₀).field x ≫ p := by
  obtain ⟨s,-,hs,w,rfl⟩ := exists_spreadAway X ∅ (by simp) p
  apply eventually_cofinite.mpr
  have hv : Function.Injective (Subtype.val : X₀ → X.left) := Subtype.val_injective
  refine (s.finite_toSet.preimage hv.injOn).subset ?_
  intro x hx
  by_contra hn
  apply hx
  refine ⟨atUnmarked X δ s hs x hn ≫ w, ?_⟩
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ w) (away_hom_ext X R₀ s hs _ _)

variable (H : GroupScheme (curve X (CommAlgCat.of k k))) [LocallyOfFiniteType H.X.hom]

/-- Principal adeles on the closed-point diagram. -/
def principal : ((L₀).generic ⟶ H.X) →* (L₀).adelic H :=
  ((L₀).diagonal H).codRestrict _ (cofinite_extension X δ)

theorem principal_injective : Function.Injective (principal X δ H) :=
  fun _ _ e => diagonal_injective X δ H (congrArg Subtype.val e)

/-- Read a principal adele back as its unique rational point. -/
def readPrincipal : (principal X δ H).range ≃* ((L₀).generic ⟶ H.X) :=
  (MonoidHom.ofInjective (principal_injective X δ H)).symm

theorem principal_read (a : (principal X δ H).range) :
    principal X δ H (readPrincipal X δ H a) = a.val :=
  congrArg Subtype.val ((readPrincipal X δ H).symm_apply_apply a)

end closedDiagram
end Langlands.Ngo.Hitchin.DiscProduct

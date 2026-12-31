import Langlands.Endoscopy.Weighted.HiggsFrameTest

/-! # Framed loop coordinates over an arbitrary parameter test -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LoopPresentation
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

variable {B : Scheme.{u}} {X A S : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C A} {x : A ⟶ X}

/-- Eliminate a map of parameter schemes by viewing its source as a test of the target. -/
@[elab_as_elim] def parameterTestRec {motive : ∀ {S : Over B}, (S ⟶ A) → Sort v}
    (f : S ⟶ A) (step : ∀ W : Over A.left, motive (testProjection A W)) : motive f := by
  suffices h : ∀ {Y : Scheme.{u}} {p : Y ⟶ B} (q : Y ⟶ A.left) (e : q ≫ A.hom = p),
      motive (S := Over.mk p) (Over.homMk q e) from h f.left (Over.w f)
  intro Y p q e
  subst p
  exact step (Over.mk q)

variable (R : RigidifiedRepresentation X J a x) (f : S ⟶ A)
local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "y₀" => f ≫ x
local notation "W₀" => Over.mk f.left
local notation "U₀" => rigidifiedPicard X J c₀ y₀

/-- The representing point of a framed torsor on the family with parameter pulled back along `f`. -/
def framedPoint : U₀ → (W₀ ⟶ R.group.X) := by
  induction f using parameterTestRec with
  | step W => exact R.point (T := W)

theorem framedPoint_test (W : Over A.left) (P : rigidifiedFiber X J a x W) :
    framedPoint R (testProjection A W) P = R.point P := rfl

theorem framedPoint_eq_iff (P Q : U₀) :
    framedPoint R f P = framedPoint R f Q ↔ IsIsomorphic P Q := by
  induction f using parameterTestRec with
  | step W => exact R.point_eq_iff (T := W) P Q

variable {T : Type (u+1)} [Category.{u} T] {F : T ⥤ Type u}
    {I : Type v} {M : Type w} {sm : I → M → M}
    [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
private local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
private local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd J.X.hom (c₀).left))
private local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd J.X.hom (c₀).left))

variable (D : TorsorCoordinates (markedTest X (f ≫ x))
    (centralizer X J ((Over.pullback X.hom).map f ≫ a)).toGrp F sm)
    (cover : ∀ Q, ∃ m L, Nonempty (Q ≅ D.pair m L))

/-- Mark the coordinates by points of the representing group on the given test. -/
def markingAt : (D.presentation cover).Marking F U₀ (W₀ ⟶ R.group.X) := by
  induction f using parameterTestRec with
  | step W => exact (torsorChartsOfCoordinates (a := a) (x := x) W D cover).marking R

theorem markingAt_glue (z : I) : (markingAt R f D cover).glue z =
    framedPoint R f ⟨D.glue z, D.sectionAt z⟩ := by
  induction f using parameterTestRec with
  | step W => rfl

theorem markingAt_point (P : U₀) : (markingAt R f D cover).point P = framedPoint R f P := by
  induction f using parameterTestRec with
  | step W => rfl

theorem markingAt_obj (m : M) (P : U₀) : (markingAt R f D cover).obj m P =
    F.elementsMk (D.pair m P.torsor) (D.chart m P.torsor P.frame) := by
  induction f using parameterTestRec with
  | step W => rfl

variable [IsGroupoid T] [Group I] [MulAction I M] (hm : ∀ z m, sm z m = z • m)
  (hf : ∃ m, Function.Injective (fun z => sm z m))

include hm hf in
/-- A free orbit of the translating action gives the product law for the marked gluing. -/
theorem markingAt_mul (z w : I) : (markingAt R f D cover).glue (z * w) =
    (markingAt R f D cover).glue z * (markingAt R f D cover).glue w := by
  obtain ⟨m, h⟩ := hf
  apply (markingAt R f D cover).glue_mul hm m _ z w
  exact fun i j e => h ((hm i m).trans (e.trans (hm j m).symm))

include hm hf in
/-- A framed pair with a specified torsor represents the class at that torsor's point. -/
theorem markingAt_pair (m : M) (P : U₀) :
    (markingAt R f D cover).pair m (framedPoint R f P) =
      Quotient.mk (isIsomorphicSetoid F.Elements)
        (F.elementsMk (D.pair m P.torsor) (D.chart m P.torsor P.frame)) := by
  rw [← markingAt_point R f D cover, ← markingAt_obj]
  exact (markingAt R f D cover).pair_point hm (markingAt_mul R f D cover hm hf) m P

end Langlands.Ngo.Hitchin.DiscProduct

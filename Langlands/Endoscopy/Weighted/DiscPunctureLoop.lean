import Langlands.Ngo.Hitchin.PicardFrameComponent
import Langlands.GroupScheme.Loop.CosetMap
import Langlands.GroupScheme.Torus.Split

/-! # Puncture sections as loops in the pulled-back group -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscLoop
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open private Langlands.GroupScheme.Loop.regularPullbackIso from Langlands.GroupScheme.Loop.CosetMap

variable {k : CommRingCat.{u}} {Y : Scheme.{u}} (J : GroupScheme Y)
  (d : Spec (CommRingCat.of (PowerSeries k)) ⟶ Y)

local notation "A₀" => selfTest k
local notation "J₁" => Functor.obj (baseChange d) J
local notation "i₀" => DiscLoop.inclusion A₀ d
local notation "e₀" => Iso.symm (Descent.pullbackComparison d (Over.hom (discSpec A₀)) d
  (selfTest_comp (k := k) d) J)

/-- The punctured disc of a specified arc, viewed over the original base. -/
abbrev arcPuncture : Over Y := Over.mk ((puncture A₀).left ≫ d)

/-- Evaluate a section on the puncture as a loop over the disc coefficient ring. -/
def punctureLoop : (arcPuncture d ⟶ J.X) ≃* (loop J₁).obj A₀ :=
  (sectionsEquiv J i₀).symm.trans <| (isoPointsEquiv e₀ _).trans <| loopEquiv J₁ A₀

/-- Evaluate a section over the entire disc as a positive loop. -/
def wholeLoop : (Over.mk d ⟶ J.X) ≃* (positive J₁).obj A₀ :=
  (sectionsEquiv J (𝟙 (Over.mk d))).symm.trans <| (isoPointsEquiv e₀ _).trans <|
    positiveEquiv J₁ A₀

theorem punctureLoop_restrict (v : Over.mk d ⟶ J.X) :
    punctureLoop J d (i₀ ≫ v) = (Loop.inclusion J₁).app A₀ (wholeLoop J d v) := by
  let w := (sectionsEquiv J (𝟙 (Over.mk d))).symm v
  have e : (sectionsEquiv J i₀).symm (i₀ ≫ v) = toDisc _ ≫ w := by
    apply (sectionsEquiv J i₀).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [sectionsEquiv_left, Over.comp_left, Over.comp_left, Category.assoc]
    exact congrArg ((i₀).left ≫ ·) (sectionsEquiv_symm_fst J (𝟙 (Over.mk d)) v).symm
  change loopEquiv J₁ A₀ ((sectionsEquiv J i₀).symm (i₀ ≫ v) ≫ (e₀).hom.hom.hom) = _
  rw [e, Category.assoc]
  exact restrict_positive J₁ A₀ (w ≫ (e₀).hom.hom.hom)

theorem punctureLoop_integral (v : arcPuncture d ⟶ J.X) :
    punctureLoop J d v ∈ integral J₁ A₀ ↔ ∃ w : Over.mk d ⟶ J.X, i₀ ≫ w = v := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(wholeLoop J d).symm p, (punctureLoop J d).injective ?_⟩
    rw [punctureLoop_restrict, MulEquiv.apply_symm_apply]
    exact hp
  · rintro ⟨w,rfl⟩
    exact ⟨wholeLoop J d w, (punctureLoop_restrict J d w).symm⟩

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
private local instance : Flat (J₁).X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom d))
private local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom d))

/-- The trivial torsor framed by the puncture section gives the coset of its loop. -/
theorem punctureLoop_class (v : arcPuncture d ⟶ J.X) :
    Quotient.mk _ (framed (k := k) (A := A₀) (G := J₁) e₀ ((trivial J).pullback d)
      (discFramePoint (trivial J) i₀ v)) =
      ofCoset J₁ A₀ (QuotientGroup.mk (punctureLoop J d v)) := by
  have e : discFramePoint (trivial J) i₀ v = (sectionsEquiv J i₀).symm v := by
    apply (sectionsEquiv J i₀).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [sectionsEquiv_left]
    exact pullback.lift_fst _ _ _
  rw [ofCoset_mk]
  apply Quotient.sound
  refine ⟨Langlands.GroupScheme.Loop.regularPullbackIso J (discGroup J₁ A₀) d e₀, ?_⟩
  change discFramePoint (trivial J) i₀ v ≫ (e₀).hom.hom.hom =
    (loopEquiv J₁ A₀).symm (punctureLoop J d v)
  rw [e]
  exact ((loopEquiv J₁ A₀).symm_apply_apply
    ((sectionsEquiv J i₀).symm v ≫ (e₀).hom.hom.hom)).symm

end Langlands.Ngo.Hitchin.DiscProduct

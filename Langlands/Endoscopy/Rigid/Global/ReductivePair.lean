import Langlands.Endoscopy.Rigid.Global.SimplyConnectedQuotient
import Langlands.Endoscopy.Rigid.Global.TorusPair
import Langlands.Endoscopy.Rigid.ReductivePullback
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # Completion of a global reductive pair -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] (X : ReductiveObject F)

/-- In characteristic zero the geometric exactness conditions over a single
algebraic closure imply those over every algebraically closed extension. -/
theorem reductivePair_valid [CharZero F] (h : X.IsValid (AlgebraicClosure F))
    (A : Type u) [Field A] [Algebra F A] [IsAlgClosed A] : X.IsValid A :=
  ⟨h.reductive, h.reductive_bar, h.mono, h.central, h.finite, h.cover,
    ReductiveObject.quotient_points h.reductive h.reductive_bar h.isFppfQuotient_of_isAlgClosed,
    ReductiveObject.quotient_kernel h.isFppfQuotient_of_isAlgClosed⟩

variable [NumberField F] (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

/-- The reductive pair and its derived cover at a place of the number field. -/
def completedReductivePair : ReductiveObject L where
  Z := baseChanged F L X.Z
  G := baseChanged F L X.G
  Gbar := baseChanged F L X.Gbar
  D := baseChanged F L X.D
  Gsc := baseChanged F L X.Gsc
  z := atCompletion v X.z
  q := atCompletion v X.q
  d := atCompletion v X.d
  π := atCompletion v X.π

open private baseChange_target from Langlands.Endoscopy.Rigid.Global.SchemeLocalization
open private compareImage from Langlands.Endoscopy.Rigid.Global.TorusPair

theorem completedReductivePair_valid (hX : X.IsValid (AlgebraicClosure F)) :
    (completedReductivePair X v).IsValid M := by
  have h := reductivePair_valid X hX M
  refine ⟨connectedReductiveFieldExtensionStatement F L X.G h.reductive,
    connectedReductiveFieldExtensionStatement F L X.Gbar h.reductive_bar,
    ?_, h.central.baseChange (baseMap F L), ?_, h.cover.fieldBaseChange L, ?_, ?_⟩
  · have := h.mono
    exact inferInstanceAs (Mono ((Over.pullback (baseMap F L)).map X.z.hom.hom))
  · have := h.finite
    exact inferInstanceAs (IsFinite (Limits.pullback.snd X.Z.X.hom (baseMap F L)))
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (coefficientBaseChangeEquiv F L M X.Gbar y)
    obtain ⟨w, rfl⟩ := (coefficientBaseChangeEquiv F L M X.G).surjective x
    exact ⟨w, (coefficientBaseChangeEquiv F L M X.Gbar).injective
      ((baseChange_target v X.q w).trans hx)⟩
  · intro x
    rw [← (coefficientBaseChangeEquiv F L M X.Gbar).map_eq_one_iff]
    exact (congrArg (· = 1) (baseChange_target v X.q x)).to_iff.trans
      ((h.ker _).trans (compareImage v X.z x))

variable {ιF : PlaceEmbeddings F (AlgebraicClosure F)} {E : PExtension ιF}
  {v} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}

/-- Localization with target written in terms of the completed reductive pair. -/
def reductiveLocalization (hX : X.IsValid (AlgebraicClosure F)) (l : LocalizingMap v E W) :
    H1sc E X.z (X.π ≫ X.d) → Rigid.AbelianizedH1 W (completedReductivePair X v).z
      ((completedReductivePair X v).π ≫ (completedReductivePair X v).d) :=
  Quot.lift (fun x => Rigid.AbelianizedH1.mk W _ _ (schemeLocalization X.z l x)) (by
    rintro _ _ ⟨c, d, rfl, rfl, h⟩
    have hh := h.localize l hX.reductive
    unfold atCompletion at hh
    rw [Functor.map_comp] at hh
    exact Quot.sound ⟨_, _, rfl, rfl, hh⟩)

theorem reductiveLocalization_mk (hX : X.IsValid (AlgebraicClosure F)) (l : LocalizingMap v E W)
    (x : SchemeRigidH1 X.z E) :
    reductiveLocalization X hX l (H1sc.mk E X.z (X.π ≫ X.d) x) =
      Rigid.AbelianizedH1.mk W _ _ (schemeLocalization X.z l x) := rfl

end Langlands.Endoscopy.Rigid.Global

import Langlands.Endoscopy.Rigid.Global.TorusCompletion
import Langlands.Endoscopy.Rigid.Global.SchemeLocalization

/-! # Global torus pairs and their completions

The torus category of Kaletha, *Global rigid inner forms*, §3.7, in the
coordinates used by local rigid Tate–Nakayama duality.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] (X : TorusObject F)

/-- A finite subgroup of a torus and the quotient torus, with exactness
on geometric points over every algebraically closed extension. -/
def IsTorusPair : Prop :=
  ∀ (A : Type u) [Field A] [Algebra F A] [IsAlgClosed A], X.IsValid A

variable [NumberField F] (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

/-- The object in the local torus category obtained by base change. -/
def completedPair : TorusObject L where
  Z := baseChanged F L X.Z
  S := GroupScheme.TorusPointsTensorGalois.baseChanged F L X.S
  Sbar := GroupScheme.TorusPointsTensorGalois.baseChanged F L X.Sbar
  z := atCompletion v X.z
  q := completionMap v X.q

open private baseChange_target from
  Langlands.Endoscopy.Rigid.Global.SchemeLocalization

private theorem compareImage {G H : GroupScheme (Spec (CommRingCat.of F))} (z : G ⟶ H)
    (x : (baseChanged F L H).affinePoints (CommAlgCat.of L M)) :
    coefficientBaseChangeEquiv F L M H x ∈ pointSubgroup M z ↔
      x ∈ pointSubgroup M (atCompletion v z) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := (coefficientBaseChangeEquiv F L M G).surjective y
    exact ⟨w, (coefficientBaseChangeEquiv F L M H).injective ((baseChange_target v z w).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (baseChange_target v z y).symm⟩

theorem completedPair_valid (h : X.IsValid M) : (completedPair X v).IsValid M := by
  refine ⟨IsTorus.baseChange (K := L) h.isTorus, IsTorus.baseChange (K := L) h.isTorus_bar,
    ?_, ?_, ?_, ?_⟩
  · have := h.mono
    exact inferInstanceAs (Mono ((Over.pullback (baseMap F L)).map X.z.hom.hom))
  · have := h.finite
    exact inferInstanceAs (IsFinite (Limits.pullback.snd X.Z.X.hom (baseMap F L)))
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (coefficientBaseChangeEquiv F L M X.Sbar.toGrp y)
    obtain ⟨w, rfl⟩ := (coefficientBaseChangeEquiv F L M X.S.toGrp).surjective x
    exact ⟨w, (coefficientBaseChangeEquiv F L M X.Sbar.toGrp).injective
      ((baseChange_target v (CommGroupScheme.groupHom X.q) w).trans hx)⟩
  · intro x
    rw [← (coefficientBaseChangeEquiv F L M X.Sbar.toGrp).map_eq_one_iff]
    exact (congrArg (· = 1) (baseChange_target v (CommGroupScheme.groupHom X.q) x)).to_iff.trans
      ((h.ker _).trans (compareImage v X.z x))

variable {X}

omit [NumberField F] in
theorem IsTorusPair.global (h : IsTorusPair X) : X.IsValid (AlgebraicClosure F) :=
  h _

theorem IsTorusPair.local (h : IsTorusPair X) : (completedPair X v).IsValid M :=
  completedPair_valid X v (h _)

end Langlands.Endoscopy.Rigid.Global

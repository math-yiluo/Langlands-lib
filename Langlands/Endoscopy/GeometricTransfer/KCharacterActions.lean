import Langlands.Endoscopy.GeometricTransfer.KPhasePairing

/-! # Actions on real character groups and their complex points -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer
open scoped Classical
local notation "Γ" => GaloisSide ℝ

theorem conjugation_ne_one : conjugation ≠ 1 := by
  intro h
  have he : Complex.conjAe = 1 := closure.autCongr.injective (h.trans (map_one _).symm)
  have hi := congrArg (fun g : ℂ ≃ₐ[ℝ] ℂ => (g Complex.I).im) he
  norm_num at hi

/-- A character group with its involution. -/
structure Characters (M : Type) [CommGroup M] where
  τ : M →* M
  involutive : Function.Involutive τ

namespace Characters
variable {M N : Type} [CommGroup M] [CommGroup N] (C : Characters M)

private def byConjugation {H : Type} [CommGroup H] (f : H →* H)
    (h : Function.Involutive f) : Γ →* MulAut H := by
  let s : MulAut H := { f with invFun := f, left_inv := h, right_inv := h }
  have hs : s * s = 1 := MulEquiv.ext h
  refine ⟨⟨fun g => if g = 1 then 1 else s, ?_⟩, ?_⟩
  · simp
  · intro g k
    rcases galois_cases g with rfl | rfl <;> rcases galois_cases k with rfl | rfl <;>
      simp [conjugation_mul, conjugation_ne_one, hs]

private theorem byConjugation_apply {H : Type} [CommGroup H] (f : H →* H)
    (h : Function.Involutive f) (x : H) : byConjugation f h conjugation x = f x := by
  let s : MulAut H := { f with invFun := f, left_inv := h, right_inv := h }
  change (if conjugation = 1 then (1 : MulAut H) else s) x = f x
  rw [ite_eq_right conjugation_ne_one]
  rfl

private def conjugate : (M →* ℂˣ) →* (M →* ℂˣ) :=
  MonoidHom.mk' (fun a => bar.comp (a.comp C.τ)) (by
    intro a b; apply MonoidHom.ext; intro m; exact map_mul bar (a (C.τ m)) (b (C.τ m)))

private theorem conjugate_involutive : Function.Involutive C.conjugate := by
  intro a
  apply MonoidHom.ext
  intro m
  change bar (bar (a (C.τ (C.τ m)))) = a m
  rw [C.involutive m]
  apply Units.ext
  exact star_star (a m).val

/-- The action on complex points in geometric character coordinates. -/
def points : Γ →* MulAut (M →* ℂˣ) := byConjugation C.conjugate C.conjugate_involutive

theorem points_apply (u : M →* ℂˣ) (m : M) : C.points conjugation u m = bar (u (C.τ m)) := by
  rw [points, byConjugation_apply]
  rfl

private def negAction : Γ →* MulAut M := byConjugation C.τ⁻¹ (by
  intro x
  change (C.τ (C.τ x)⁻¹)⁻¹ = x
  rw [map_inv, inv_inv, C.involutive x])

private theorem negAction_apply (m : M) : C.negAction conjugation m = (C.τ m)⁻¹ := by
  unfold negAction
  erw [byConjugation_apply]
  rfl

/-- Inversion twist of the action on geometric characters, inflated to the Weil group. -/
def twist : RealWeil →* MulAut M := C.negAction.comp MW.realWeilProjection.toMonoidHom

theorem twist_apply (m : M) : C.twist RealWeil.j m = (C.τ m)⁻¹ := by
  change C.negAction (MW.realWeilProjection RealWeil.j) m = _
  rw [← conjugation_eq, negAction_apply]

theorem twist_cases (w : RealWeil) : C.twist w = 1 ∨ C.twist w = C.twist RealWeil.j := by
  change C.negAction (MW.realWeilProjection w) = 1 ∨
    C.negAction (MW.realWeilProjection w) = C.negAction (MW.realWeilProjection RealWeil.j)
  rcases galois_cases (MW.realWeilProjection w) with h | h
  · left; rw [h, map_one]
  · right; rw [h, conjugation_eq]

/-- The phase evaluation in one degree. -/
def unitEvaluation : (M →* ℂˣ) →* M →* ℂˣ :=
  MonoidHom.mk' (fun a => Circle.toUnits.comp (phase.comp a)) (by
    intro a b; apply MonoidHom.ext; intro x
    exact map_mul (Circle.toUnits.comp phase) (a x) (b x))

theorem adjoint (a : M →* ℂˣ) (m : M) :
    unitEvaluation (C.points conjugation a) m = unitEvaluation a (C.twist RealWeil.j m) := by
  change Circle.toUnits (phase (C.points conjugation a m)) =
    Circle.toUnits (phase (a (C.twist RealWeil.j m)))
  rw [C.points_apply, C.twist_apply, phase_bar, map_inv a, map_inv phase]

variable (D : Characters N) (p : M →* N) (h : ∀ x, p (C.τ x) = D.τ (p x))

include h in
theorem points_comp (g : Γ) (u : N →* ℂˣ) :
    (D.points g u).comp p = C.points g (u.comp p) := by
  rcases galois_cases g with rfl | rfl
  · rw [map_one, map_one]; rfl
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, points_apply, points_apply, MonoidHom.comp_apply, h]

include h in
theorem twist_map (w : RealWeil) (x : M) : p (C.twist w x) = D.twist w (p x) := by
  change p (C.negAction (MW.realWeilProjection w) x) = D.negAction (MW.realWeilProjection w) (p x)
  rcases galois_cases (MW.realWeilProjection w) with h' | h'
  · rw [h', map_one, map_one]; rfl
  rw [h', negAction_apply, negAction_apply, map_inv, h]

end Characters
end Langlands.Endoscopy.GeometricTransfer.RealPhase

import Langlands.Endoscopy.Weighted.DiagonalTransition

/-! # Sections and two-fibre interpolation on the diagonal cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Filter

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) {s r : Bool}

/-- Compatibility for the two local functions of a degree `m` section. -/
def Glues (h : s ≠ r) (m : ℕ) (x : P.rationalPatch s) (y : P.rationalPatch r) : Prop :=
  P.restrictPatch r y = P.transition h (P.restrictPatch s x) * P.restrictPatch r (P.parameter r) ^ m

variable {P} {h : s ≠ r} {m : ℕ} {x : P.rationalPatch s} {y : P.rationalPatch r}

theorem Glues.symm (hg : P.Glues h m x y) : P.Glues h.symm m y x := by
  unfold Glues at *
  rw [hg, map_mul, map_pow]
  have he (z : P.Overlap s) : P.transition h.symm (P.transition h z) = z :=
    Subtype.ext (P.changeChart_twice h z.val)
  rw [he, mul_assoc, ← mul_pow, mul_comm (P.transition h.symm _),
    P.transition_parameter h.symm, one_pow, mul_one]

theorem Glues.add {x' : P.rationalPatch s} {y' : P.rationalPatch r}
    (hg : P.Glues h m x y) (hg' : P.Glues h m x' y') : P.Glues h m (x + x') (y + y') := by
  unfold Glues at *
  rw [map_add, hg, hg', map_add, map_add, add_mul]

theorem Glues.smul (hg : P.Glues h m x y) (a : k) : P.Glues h m (a • x) (a • y) := by
  unfold Glues at *
  rw [map_smul, hg, map_smul, map_smul, smul_mul_assoc]

theorem Glues.deck (hg : P.Glues h m x y) (ξ : rootsOfUnity n K) :
    P.Glues h m (P.rationalDeck s ξ x) (P.rationalDeck r ξ y) := by
  unfold Glues at *
  rw [← P.overlapDeck_restrict, hg, map_mul, map_pow, transition_deck,
    overlapDeck_restrict, overlapDeck_restrict, rationalDeck_parameter]

variable (P)

/-- Clearing a denominator on the overlap leaves an arbitrary order of vanishing
on the other marked fibre as the twisting degree grows. -/
theorem eventually_glues (h : s ≠ r) (x : P.rationalPatch s) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ y : P.rationalPatch r,
      P.Glues h m x y ∧ P.parameter r ^ N ∣ y := by
  let := (P.restrictPatch r).toRingHom.toAlgebra
  have : IsLocalization.Away (P.parameter r) (P.Overlap r) := P.restrictPatch_localization r
  obtain ⟨d, a, ha⟩ := IsLocalization.Away.surj (P.parameter r)
    (P.transition h (P.restrictPatch s x))
  change P.transition h (P.restrictPatch s x) * P.restrictPatch r (P.parameter r) ^ d =
    P.restrictPatch r a at ha
  filter_upwards [eventually_ge_atTop (d + N)] with m hm
  refine ⟨a * P.parameter r ^ (m - d), ?_, dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩
  unfold Glues
  rw [map_mul, map_pow, ← ha, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : d ≤ m)]

/-- Functions on the two rational charts, ordered with `y = 1` first. -/
abbrev Pair := P.rationalPatch true × P.rationalPatch false

/-- Local functions obeying the degree `m` transition across the parameter open. -/
def sections (m : ℕ) : Submodule k P.Pair where
  carrier := {z | P.Glues (by decide : true ≠ false) m z.1 z.2}
  zero_mem' := by simp [Glues]
  add_mem' := fun {_ _} h₁ h₂ => Glues.add h₁ h₂
  smul_mem' := fun a _ h => Glues.smul h a

/-- The two deck transformations acting on a pair of functions. -/
def onPair : rootsOfUnity n K →* Module.End k P.Pair where
  toFun ξ := (P.rationalDeck true ξ).toLinearEquiv.toLinearMap.prodMap
    (P.rationalDeck false ξ).toLinearEquiv.toLinearMap
  map_one' := by ext z <;> simp
  map_mul' ξ η := by ext z <;> simp

theorem onPair_apply (ξ : rootsOfUnity n K) (z : P.Pair) :
    P.onPair ξ z = (P.rationalDeck true ξ z.1, P.rationalDeck false ξ z.2) := rfl

theorem onPair_mem (ξ : rootsOfUnity n K) {z : P.Pair} (hz : z ∈ P.sections m) :
    P.onPair ξ z ∈ P.sections m := Glues.deck hz ξ

/-- Any pair of prescribed functions can be matched to the given orders on the two
marked fibres in all sufficiently high degrees. -/
theorem eventually_sections (N M : ℕ) (z : P.Pair) : ∀ᶠ m : ℕ in atTop,
    ∃ w ∈ P.sections m, P.parameter true ^ N ∣ w.1 - z.1 ∧
      P.parameter false ^ M ∣ w.2 - z.2 := by
  filter_upwards [P.eventually_glues (by decide : true ≠ false) z.1 M,
    P.eventually_glues (by decide : false ≠ true) z.2 N] with m h₁ h₂
  obtain ⟨b, hb, hb'⟩ := h₁
  obtain ⟨a, ha, ha'⟩ := h₂
  refine ⟨(z.1 + a, b + z.2), hb.add ha.symm, ?_, ?_⟩
  · simpa using ha'
  · simpa using hb'

end Langlands.Endoscopy.Weighted.DiagonalPencil

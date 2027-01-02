import Langlands.Stabilization.Descent.DescentFits
import Langlands.Stabilization.Descent.DescentNumberingProof
import Langlands.Stabilization.Descent.DescentReturnProof
import Langlands.Stabilization.Descent.DescentFoldProof
import Langlands.Stabilization.Descent.DescentRootCountProof
import Langlands.Stabilization.Descent.DescentOrbitCountProof

/-! # Subsystem exclusions from the rank and pairing bounds -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent.DescentGeometry

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank

variable {F : Type} [Field F] {G B : Pinned F} {T : Triple G B} {i : Vertex B}
  {a : ℚ} {k : Kind} {d n : ℕ} {H : Shape}

private theorem notEven {M : Matrix (Fin n) (Fin n) ℤ} {b : Fin n → ℚ}
    (h : HasNumbering T i M b) (x y : Fin n) (hp : M x y = -1)
    (hx : b x = a) (hy : b y = a) : ¬ evenAt T i a := by
  intro he
  obtain ⟨e, hM, _, hb⟩ := h
  have h' := he (e x) (e y) ((hb x).trans hx) ((hb y).trans hy)
  rw [hM, hp] at h'
  obtain ⟨z, hz⟩ := h'
  omega

private theorem card_component {M : Matrix (Fin n) (Fin n) ℤ} {b : Fin n → ℚ}
    (h : HasNumbering T i M b) : Nat.card (component i) = n := by
  obtain ⟨e, _⟩ := h
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

-- At rank two the reversed name uses this same list via `Fits.rankTwo`.
private theorem rankTwoFits (hr : rankRoom (d * 2) H) (ht : H ≠ .triality) :
    Fits (.BC 2) H d := by
  cases H with
  | evenA m => exact .evenB le_rfl hr
  | oddA m => exact .oddB le_rfl hr
  | orthogonal m => exact .orthogonalB le_rfl hr.1 hr.2
  | exceptional => exact .exceptionalB le_rfl hr
  | triality => contradiction

private theorem fits_of_limits (h : Numbered T i a k) (limits : FoldLimits T i a k H d) :
    Fits k H d := by
  obtain ⟨hd, hr, ht, he⟩ := limits
  cases k with
  | identity => exact False.elim h
  | BC n =>
    obtain ⟨hn, h⟩ := h
    rw [card_component h] at hr
    have ht' : H ≠ .triality := fun e => by cases ht.mpr e
    by_cases h2 : n = 2
    · subst n
      exact rankTwoFits hr ht'
    have hne : ¬ evenAt T i a := by
      refine notEven h ⟨0, by omega⟩ ⟨1, by omega⟩ ?_ ?_ ?_
      · simp [CartanMatrix.B, Fin.ext_iff, show 1 ≠ n - 1 by omega]
      · exact ite_eq_right (show 0 + 1 ≠ n by omega)
      · exact ite_eq_right (show 1 + 1 ≠ n by omega)
    cases H with
    | evenA m => exact .evenB hn hr
    | oddA m => exact (hne he).elim
    | orthogonal m => exact .orthogonalB hn hr.1 hr.2
    | exceptional => exact .exceptionalB hn hr
    | triality => contradiction
  | CB n =>
    obtain ⟨hn, h⟩ := h
    rw [card_component h] at hr
    have ht' : H ≠ .triality := fun e => by cases ht.mpr e
    by_cases h2 : n = 2
    · subst n
      exact .rankTwo (rankTwoFits hr ht')
    have hn3 : 3 ≤ n := by omega
    have hne : ¬ evenAt T i (2 * a) := by
      refine notEven h ⟨0, by omega⟩ ⟨1, by omega⟩ ?_ ?_ ?_
      · simp [CartanMatrix.C, Fin.ext_iff]
      · exact ite_eq_right (show 0 + 1 ≠ n by omega)
      · exact ite_eq_right (show 1 + 1 ≠ n by omega)
    cases H with
    | evenA m | orthogonal m => exact (hne he).elim
    | oddA m => exact .oddC hn3 hr
    | exceptional => exact .exceptionalC hn3 hr
    | triality => contradiction
  | F4 =>
    rw [card_component h] at hr
    have hne₁ : ¬ evenAt T i a := notEven h 0 1 rfl rfl rfl
    have hne₂ : ¬ evenAt T i (2 * a) := notEven h 2 3 rfl rfl rfl
    cases H with
    | evenA m | orthogonal m => exact (hne₂ he).elim
    | oddA m => exact (hne₁ he).elim
    | exceptional =>
      change d * 4 ≤ 4 at hr
      obtain rfl : d = 1 := by omega
      exact .f4
    | triality => cases ht.mpr rfl
  | G2 =>
    rw [card_component h] at hr
    obtain rfl := ht.mp rfl
    change d * 2 ≤ 2 at hr
    obtain rfl : d = 1 := by omega
    exact .g2

end Langlands.Stabilization.Descent.DescentGeometry

namespace Langlands.Stabilization.Descent

open DescentGeometry

/-- Assemble the geometric subsystem comparison using the same cycle,
component, profile and choice of scale throughout. -/
theorem descentFits_of (hn : DescentNumberingStatement) (ht : DescentReturnStatement)
    (hf : DescentFoldStatement)
    (hr : DescentRootCountStatement) (ho : DescentOrbitCountStatement) :
    DescentFitsStatement := by
  intro F _ _ V A P p G B T W i D k hw hd hp hk
  obtain ⟨a, ha, h⟩ := hn T i k hp hk
  have hb := ht W i D hw hd
  exact ⟨fits_of_limits h (hf W i D a k hw hd hb ha h),
    ho W i D a k hw hd hb ha h (hr T i a k ha h)⟩

/-- The cycle admits the actual number of copies of the component.
At saturation the first system meets every twist orbit in the row. -/
theorem descentFits : DescentFitsStatement :=
  descentFits_of descentNumbering descentReturn descentFold descentRootCount descentOrbitCount

end Langlands.Stabilization.Descent

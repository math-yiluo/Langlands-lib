import Langlands.Endoscopy.Weighted.DiagramRootScale

/-! # The root scale and Cartan formulas of a twisted diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

namespace DiagramRootCase

theorem normFactor_pos (c : DiagramRootCase) : 0 < c.normFactor := by
  cases c <;> decide

/-- The norm factor is `2` only off the first row, where `2 ∣ d`. -/
theorem coprime_normFactor {c : DiagramRootCase} {p d : ℕ} (hd : Nat.Coprime p d)
    (h2 : c ≠ .typeOne → 2 ∣ d) : Nat.Coprime p c.normFactor := by
  cases c
  · exact Nat.coprime_one_right p
  · exact hd.coprime_dvd_right (h2 fun h => nomatch h)
  · exact Nat.coprime_one_right p
  · exact Nat.coprime_one_right p

end DiagramRootCase

variable {D D' E A B : BasedDatum.{0,0,0}}

namespace DiagramTorusMaps

variable (T : DiagramTorusMaps D D' E A B)

/-- The kernel description with `m = 1` and `y = x` gives `π (s x) = π x`. -/
theorem π_twist (x : D.Y) : T.π (diagramTwist (D := D) T.θ x) = T.π x := by
  have h : T.π (x - diagramTwist (D := D) T.θ x) = 0 :=
    (T.quotient.kernel _).mpr ⟨1, one_pos, x, one_smul ℕ _⟩
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem π_twist_pow (l : ℕ) (x : D.Y) :
    T.π ((diagramTwist (D := D) T.θ ^ l) x) = T.π x := by
  rw [LinearEquiv.pow_apply]
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', π_twist, ih]

/-- Projection of a norm of length `d` is `d` times the projection. -/
theorem π_diagramNorm (d : ℕ) (x : D.Y) :
    T.π (diagramNorm (D := D) T.θ d x) = d • T.π x := by
  rw [diagramNorm, map_sum]
  simp only [T.π_twist_pow]
  rw [Finset.sum_const, Finset.card_range]

theorem twist_pow_f (l : ℕ) (y : E.Y) :
    (diagramTwist (D := D) T.θ ^ l) (T.f y) = T.f y := by
  rw [LinearEquiv.pow_apply]
  exact Function.iterate_fixed (T.fixed y) l

/-- On the fixed lattice a root sum of length `d` is `d` evaluations. -/
theorem diagramRootSum_f (d : ℕ) (α : D.I) (y : E.Y) :
    diagramRootSum (D := D) T.θ d α (T.f y) =
      d • D.datum.toLinearMap (D.datum.root α) (T.f y) := by
  rw [diagramRootSum]
  simp only [T.twist_pow_f]
  rw [Finset.sum_const, Finset.card_range]

end DiagramTorusMaps

namespace DiagramRootTable

variable {T : DiagramTorusMaps D D' E A B} (P : DiagramRootTable T)

theorem multiplier_pos (i : A.I) : 0 < P.multiplier i :=
  Nat.mul_pos (P.row i).normFactor_pos (P.positive i)

theorem coprime_multiplier (i : A.I) {p : ℕ} (hp : Nat.Coprime p T.n) :
    Nat.Coprime p (P.multiplier i) := by
  have hd : Nat.Coprime p (P.d i) := hp.coprime_dvd_right (P.divides i)
  exact Nat.Coprime.mul_right (DiagramRootCase.coprime_normFactor hd (P.even i)) hd

theorem π_f_e₂_coroot (i : A.I) :
    T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i)))) =
      P.multiplier i • T.e₁ (A.datum.coroot i) := by
  rw [P.secondCoroot i, map_nsmul, T.π_diagramNorm, P.firstCoroot i, multiplier,
    smul_smul, smul_smul]
  congr 1
  ring

theorem cartan (i j : A.I) :
    P.multiplier j • A.datum.toLinearMap (A.datum.root i) (A.datum.coroot j) =
      P.multiplier i • B.datum.toLinearMap (B.datum.root (P.matchRoot i))
        (B.datum.coroot (P.matchRoot j)) := by
  have hx : T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot j)))) =
      T.e₁ (P.multiplier j • A.datum.coroot j) := by
    rw [map_nsmul]
    exact P.π_f_e₂_coroot j
  have h := P.firstRoot i _ _ hx
  rw [map_nsmul, T.diagramRootSum_f] at h
  rw [h, P.secondRoot i, smul_smul, smul_smul, multiplier]
  congr 1
  ring

end DiagramRootTable

theorem diagramRootScale : DiagramRootScaleStatement := by
  intro D D' E A B T P i
  exact ⟨P.multiplier_pos i, fun _ hp => P.coprime_multiplier i hp, P.π_f_e₂_coroot i,
    fun j => P.cartan i j⟩

end Langlands.Endoscopy.Weighted

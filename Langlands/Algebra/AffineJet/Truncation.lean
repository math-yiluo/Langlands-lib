import Langlands.Algebra.AffineJet

/-! # Truncation and admissibility of affine jets -/

namespace Langlands.AffineJet

variable {k J : Type*} [CommRing k] {M N : ℕ}

/-- Zero extension realizes any prescribed jet. -/
theorem truncate_lift (z : J × Fin N → k) : truncate N (lift z) = z := by
  funext ⟨j, i⟩
  exact (PowerSeries.coeff_mk _ _).trans (dite_eq_left i.isLt)

/-- Two arcs have the same jet exactly when their coordinates agree modulo `X ^ N`. -/
theorem truncate_eq_iff (N : ℕ) (x y : J → PowerSeries k) :
    truncate N x = truncate N y ↔ ∀ j, PowerSeries.X ^ N ∣ x j - y j := by
  constructor
  · intro h j
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, sub_eq_zero]
    exact congrFun h (j, ⟨i, hi⟩)
  · intro h
    funext ⟨j, i⟩
    have he := PowerSeries.X_pow_dvd_iff.mp (h j) i.val i.isLt
    rw [map_sub, sub_eq_zero] at he
    exact he

/-- Projecting a truncated arc retains precisely the lower coefficients. -/
theorem project_truncate (h : M ≤ N) (x : J → PowerSeries k) :
    project h (truncate N x) = truncate M x := rfl

variable {S : Set (J → PowerSeries k)}

/-- All extensions of the shorter jets of an admissible set occur in its longer image. -/
theorem Admissible.image_eq_preimage (hS : Admissible M S) (h : M ≤ N) :
    truncate N '' S = project h ⁻¹' (truncate M '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (project_truncate h x).symm⟩
  · intro hz
    refine ⟨lift z, ?_, truncate_lift z⟩
    unfold Admissible at hS
    rw [hS]
    change truncate M (lift z) ∈ truncate M '' S
    rw [← project_truncate h, truncate_lift]
    exact hz

/-- Admissibility persists at every higher level. -/
theorem Admissible.mono (hS : Admissible M S) (h : M ≤ N) : Admissible N S := by
  unfold Admissible
  rw [hS.image_eq_preimage h]
  exact hS

/-- Coefficient truncation, congruence and the projection rule for cylinders. -/
theorem truncation : TruncationStatement := by
  intro k J _ M N
  exact ⟨truncate_lift, truncate_eq_iff N, fun h =>
    ⟨project_truncate h, fun _ hS => ⟨hS.mono h, hS.image_eq_preimage h⟩⟩⟩

end Langlands.AffineJet

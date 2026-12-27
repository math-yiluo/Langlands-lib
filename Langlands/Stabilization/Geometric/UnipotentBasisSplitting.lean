import Langlands.Stabilization.Geometric.UnipotentIntervalIntegrals

/-! # Splitting with ordinary orbital basis coordinates on the whole Levi interval -/

noncomputable section
open Langlands.Global Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace LeviInduction

variable (I : LeviInduction A) {B : CoefficientCase.{u,v,w,r} F}
    (h : I.M = B) {Y : A.Enlargement S} {Z : B.Enlargement S}
    (P : UnipotentSeries.Pair Y) (Q : UnipotentSeries.Pair Z)

/-- The ordinary orbital entry of the adjoint restriction, before converting
any of the quotient measures to those of the rational series. -/
def orbitalAt (b : Q.B) (x : P.B) : ℂ := by
  subst B
  exact I.resΓ (A.D.orbital (P.P.P.rep x).orbitalClass) (I.M.D.orbital (Q.P.P.rep b).orbitalClass)

theorem weighted_at (r : B.Z.unramifiedClasses B.V S → ℂ) (y : Q.C) (x : P.B) :
    Q.R.weighted Q.z r y * I.restrictedAt h P Q y x =
      r (Q.R.added y) * (Q.Q.P.ratio y : ℂ) * I.orbitalAt h P Q (Q.R.old y) x /
        (P.P.P.ratio x : ℂ) := by
  subst B
  exact I.weighted_matrix P.P Q r y x

end LeviInduction

namespace OrbitalLevis.IntervalIntegrals

attribute [local instance] OrbitalLevis.enumerate leviIntervals leviInitials

variable {L : OrbitalLevis A} [PartialOrder L.Index] {Y : L.Level S}
    {P : ∀ M, UnipotentSeries.Pair (Y.atLevi M)} (D : IntervalIntegrals Y P)

def strictOrbital : ∀ M K, M < K → (P M).B → (P K).B → ℂ :=
  WithTop.recTopCoe (fun _ h => (not_top_lt h).elim) fun i =>
    WithTop.recTopCoe (fun _ => (L.levi i).orbitalAt rfl (P ⊤) (P ↑i)) fun j h =>
      (D.inside i j (WithTop.coe_lt_coe.mp h)).orbitalAt (D.source i j _) (P ↑j) (P ↑i)

/-- Use the identity matrix on a diagonal of the interval. -/
def orbital (M K : WithTop L.Index) (b : (P M).B) (x : (P K).B) : ℂ :=
  if h : K = M then (if (h ▸ x : (P M).B) = b then 1 else 0)
  else if e : M < K then D.strictOrbital M K e b x else 0

/-- The ordinary orbital integral of the added test on the diagonal and
the weighted orbital integral at a strict inclusion. -/
def weight (M K : WithTop L.Index) : (L.groupAt M).Z.unramifiedClasses (L.groupAt M).V S → ℂ :=
  if K = M then fun k => (Y.atLevi M).P.orbital k (Y.testAt D.t M)
  else if e : M < K then D.strictWeight M K e else 0

theorem strict_entry (M K : WithTop L.Index) (e : M < K) (y : (P M).C) (x : (P K).B) :
    (P M).R.weighted (P M).z (D.strictWeight M K e) y * D.strictMatrix M K e y x =
      D.strictWeight M K e ((P M).R.added y) * ((P M).Q.P.ratio y : ℂ) *
        D.strictOrbital M K e ((P M).R.old y) x / ((P K).P.P.ratio x : ℂ) := by
  induction M using WithTop.recTopCoe with
  | top => exact (not_top_lt e).elim
  | coe i =>
    induction K using WithTop.recTopCoe with
    | top => exact (L.levi i).weighted_matrix (P ⊤).P (P ↑i) (Y.r i) y x
    | coe j =>
      exact (D.inside i j (WithTop.coe_lt_coe.mp e)).weighted_at (D.source i j _)
        (P ↑j) (P ↑i) (D.localWeight i j (WithTop.coe_lt_coe.mp e)) y x

/-- The scale placed on the new coordinates cancels at every intermediate Levi. -/
theorem entry (M K : WithTop L.Index) (y : (P M).C) (x : (P K).B) :
    D.unit M K y * D.matrix M K y x =
      D.weight M K ((P M).R.added y) * ((P M).Q.P.ratio y : ℂ) *
        D.orbital M K ((P M).R.old y) x / ((P K).P.P.ratio x : ℂ) := by
  by_cases h : K = M
  · subst K
    rw [D.diagonal, D.restrict, UnipotentSeries.Restriction.unit,
      UnipotentSeries.Restriction.weighted, UnipotentSeries.Restriction.ind,
      weight, ite_eq_left rfl, orbital, dite_eq_left rfl]
    by_cases hx : x = (P M).R.old y
    · rw [ite_eq_left hx, ite_eq_left hx]
      field_simp
    · simp [hx]
  · by_cases e : M < K
    · rw [unit, ite_eq_right h, dite_eq_left e, matrix, dite_eq_right h, dite_eq_left e,
        weight, ite_eq_right h, dite_eq_left e, orbital, dite_eq_right h, dite_eq_left e]
      exact D.strict_entry M K e y x
    · simp [unit, weight, h, e]

/-- Splitting expressed on the orbital basis in the old and enlarged groups. -/
def BasisSplitting : Prop :=
  ∀ H M, M < H → ∀ y f, D.largeJ H M y f / ((P M).Q.P.ratio y : ℂ) =
    ∑ K ∈ Icc M H, D.weight M K ((P M).R.added y) *
      ∑ x, D.orbital M K ((P M).R.old y) x * (D.J H K x f / ((P K).P.P.ratio x : ℂ))

theorem splitting_iff : D.BasisSplitting ↔
    ∀ H M, M < H → ∀ y f, D.largeJ H M y f =
      ∑ K ∈ Icc M H, D.unit M K y * ∑ x, D.matrix M K y x * D.J H K x f := by
  unfold BasisSplitting
  refine forall_congr' fun H => forall_congr' fun M => forall_congr' fun _ =>
    forall_congr' fun y => forall_congr' fun f => ?_
  rw [div_eq_iff (Units.ne_zero _)]
  apply iff_of_eq
  apply congrArg (fun z : ℂ => D.largeJ H M y f = z)
  rw [sum_mul]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc (D.unit M K y), D.entry]
  ring

end OrbitalLevis.IntervalIntegrals
end Langlands.Stabilization.Geometric

import Langlands.Stabilization.Geometric.UnipotentSeries
import Langlands.Stabilization.Geometric.UnipotentRestriction

/-! # Diagonal unipotent induction in rational coordinates -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.UnipotentSeries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F} {B C : Type u}
    (Y : A.Enlargement S) (P : UnipotentSeries A.D B) (Q : UnipotentSeries Y.D C)

/-- Restrict the same rational class, retaining the bounded class at the new places. -/
structure Restriction where
  old : C → B
  onto : Function.Surjective old
  rational : ∀ y, (P.P.rep (old y)).unipotentFactorClass =
    A.G.rationalClassAt A.V (Q.P.rep y).i ((Q.P.rep y).s⁻¹ * (Q.P.rep y).x)
  added : C → A.Z.unramifiedClasses A.V S
  factors : ∀ y, (Q.P.rep y).orbitalClass =
    Y.P.productClass (P.P.rep (old y)).orbitalClass (added y)

/-- Select the restriction simultaneously on the two series. -/
def restrict [Fintype B] (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}) : Restriction Y P Q := by
  let U := ((hf Y).2 Q.P).exists.choose
  have hu : U.toUnipotentLifts = Q.P := ((hf Y).2 Q.P).exists.choose_spec
  have ht (y) : (Q.labels y).val = (U.rep y).unipotentFactorClass := by
    rw [hu, Q.tag]
  have h := hr.2 Y P.K P.good P.P U P.labels Q.labels P.tag ht
  let ρ := h.choose
  have hh := h.choose_spec
  refine ⟨ρ, hh.1, fun y => ?_, U.added, fun y => ?_⟩
  · rw [← hu]
    exact (hh.2 y).1
  · rw [← hu]
    exact (U.factors y).trans (congrArg (fun c => Y.P.productClass c (U.added y)) (hh.2 y).2.1)

namespace Restriction

variable {Y P Q} (R : Restriction Y P Q)

theorem added_eq (y : C) (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S)
    (he : (Q.P.rep y).orbitalClass = Y.P.productClass c k) : R.added y = k := by
  have eq := congrArg Y.D.orbital ((R.factors y).symm.trans he)
  have hp := congrArg (fun d => Finsupp.single d (1 : ℂ)) eq
  rw [← Y.P.pair_orbital, ← Y.P.pair_orbital, Y.I.pair_eq, Y.I.pair_eq] at hp
  have hm := Finsupp.single_left_injective one_ne_zero hp
  exact congrArg Prod.snd (Y.I.product_injective
    (a₁ := (A.D.orbital (P.P.rep (R.old y)).orbitalClass, R.added y)) (a₂ := (A.D.orbital c, k)) hm)

theorem unique (R' : Restriction Y P Q) : R = R' := by
  have ho : R.old = R'.old := funext fun y => P.distinct ((R.rational y).trans (R'.rational y).symm)
  have ha : R.added = R'.added := funext fun y => R.added_eq y _ _ (R'.factors y)
  cases R
  cases R'
  congr

/-- A scalar may be moved from the induction row to the integral at the new places. -/
def ind (z : C → ℂˣ) (y : C) (x : B) : ℂ :=
  if x = R.old y then (Q.P.ratio y : ℂ) / ((z y : ℂ) * (P.P.ratio x : ℂ)) else 0

def weighted (z : C → ℂˣ) (r : A.Z.unramifiedClasses A.V S → ℂ) (y : C) : ℂ :=
  (z y : ℂ) * r (R.added y)

def unit (z : C → ℂˣ) (t : Y.P.tests) : C → ℂ := R.weighted z (fun k => Y.P.orbital k t)

theorem tensor [Fintype B] (z : C → ℂˣ) (t : Y.P.tests) (y : C) (f : A.T.space) :
    R.unit z t y * (∑ x, R.ind z y x * OrbitalLift.value (P.P.measure x) f) =
      OrbitalLift.value (Q.P.measure y) (Y.P.tensor f t) := by
  have hv := Y.P.pair_apply (A.D.orbital (P.P.rep (R.old y)).orbitalClass) (R.added y) f t
  rw [Y.P.pair_orbital, Finsupp.sum_single_index (by simp), one_mul, ← R.factors] at hv
  rw [Finset.sum_eq_single (R.old y), (Q.P.realizes y).value_eq, hv,
    (P.P.realizes (R.old y)).value_eq, ind, ite_eq_left rfl, unit, weighted]
  · field_simp
  · intro x _ hx
    rw [ind, ite_eq_right hx, zero_mul]
  · simp

theorem compatible (z : C → ℂˣ) (t : Y.P.tests) (r : A.Z.unramifiedClasses A.V S → ℂ)
    (ht : ∀ y, Y.P.orbital (R.added y) t ≠ 0) (y : C) (c : A.ζ.OrbitalClass A.V)
    (k : A.Z.unramifiedClasses A.V S) (he : (Q.P.rep y).orbitalClass = Y.P.productClass c k) :
    Y.P.orbital k t ≠ 0 ∧ R.weighted z r y * Y.P.orbital k t = r k * R.unit z t y := by
  have hk := R.added_eq y c k he
  subst k
  refine ⟨ht y, ?_⟩
  unfold unit weighted
  ring

end Restriction
end Langlands.Stabilization.Geometric.UnipotentSeries

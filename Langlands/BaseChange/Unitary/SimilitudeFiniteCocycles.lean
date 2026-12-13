import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.RegularUnitClasses
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.PowerClasses

/-! # Finiteness of classes detected by finite group cocycles -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

variable {Γ A : Type} [Group Γ] [Fintype Γ] [CommGroup A]

/-- Products over the group trivialize the order-th power of a cocycle. -/
private theorem cocycle_pow_prod (ρ : Γ → A →* A) (z : Γ → A)
    (hz : ∀ s t, z (s * t) = ρ s (z t) * z s) (s : Γ) :
    z s ^ Fintype.card Γ = (∏ t, z t) / ρ s (∏ t, z t) := by
  have h : (∏ t, z t) = ∏ t, z (s * t) := (Equiv.prod_comp (Equiv.mulLeft s) z).symm
  apply (eq_div_iff_mul_eq').mpr
  conv_rhs => rw [h]
  simp_rw [hz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  exact mul_comm _ _

/-- A finite family of invariants separates cocycles up to coboundary whenever
power classes and torsion of the coefficient group are finite at the group order. -/
theorem exists_finite_cocycle_code {X : Type} (ρ : Γ → A →* A) (z : X → Γ → A)
    (hz : ∀ x s t, z x (s * t) = ρ s (z x t) * z x s)
    (hA : PowerClassFinite (Fintype.card Γ) A) :
    ∃ (I : Type) (_ : Finite I) (code : X → I), ∀ x y, code x = code y →
      ∃ a : A, ∀ s, z y s = z x s * (ρ s a / a) := by
  classical
  let m := Fintype.card Γ
  let Q := A ⧸ (powMonoidHom m : A →* A).range
  let b (x : X) := ∏ t, z x t
  let q (x : X) : Q := b x
  let j (x : X) : Set.range q := ⟨q x, x, rfl⟩
  let r (i : Set.range q) : X := i.property.choose
  have root (x : X) : ∃ a : A, a ^ m = (b (r (j x)))⁻¹ * b x :=
    QuotientGroup.eq.mp (show q (r (j x)) = q x from (j x).property.choose_spec)
  choose a ha using root
  let w (x : X) (s : Γ) := z x s * (ρ s (a x) / a x)
  have hw (x : X) (s : Γ) : w x s ^ m = z (r (j x)) s ^ m := by
    change (z x s * (ρ s (a x) / a x)) ^ m = _
    rw [mul_pow, div_pow, ← map_pow, ha, map_mul, map_inv]
    have hp (y : X) : z y s ^ m = b y / ρ s (b y) := cocycle_pow_prod ρ _ (hz y) s
    rw [hp x, hp (r (j x))]
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_div_div_comm, ← mul_div_assoc,
      div_mul_div_cancel, div_self', one_div, inv_div]
  let residual (x : X) (s : Γ) : {a : A // a ^ m = 1} :=
    ⟨w x s / z (r (j x)) s, by rw [div_pow, hw, div_self']⟩
  let : Finite Q := hA.1
  let : Finite {a : A // a ^ m = 1} := hA.2
  refine ⟨Set.range q × (Γ → {a : A // a ^ m = 1}), inferInstance,
    fun x => (j x, residual x), ?_⟩
  intro x y he
  have hj : j x = j y := congrArg Prod.fst he
  refine ⟨a x / a y, fun s => ?_⟩
  have h : w x s / z (r (j x)) s = w y s / z (r (j y)) s :=
    congrArg Subtype.val (congrFun (congrArg Prod.snd he) s)
  rw [hj] at h
  have heq : z x s * (ρ s (a x) / a x) = z y s * (ρ s (a y) / a y) := div_left_inj.mp h
  rw [map_div, div_div_div_comm, ← mul_div_assoc, heq, mul_div_cancel_right]

/-- Pass from finite cocycle codes to the finite representatives used in local matching. -/
theorem nonempty_similitudeFibreRepresentatives_of_cocycles {X : Type} [Group X]
    {θ : X →* X} {p : X → Prop} (ρ : Γ → A →* A) (z : Subtype p → Γ → A)
    (hz : ∀ x s t, z x (s * t) = ρ s (z x t) * z x s)
    (hA : PowerClassFinite (Fintype.card Γ) A)
    (hd : ∀ x y, (∃ a : A, ∀ s, z y s = z x s * (ρ s a / a)) →
      IsTwistedConjugate ⊤ θ x.val y.val) : Nonempty (SimilitudeFibreRepresentatives θ p) := by
  obtain ⟨I, hI, code, hc⟩ := exists_finite_cocycle_code ρ z hz hA
  obtain ⟨r⟩ := nonempty_representatives_of_codes (X := {x | p x}) code (fun x y h => hd x y (hc x y h))
  exact ⟨⟨r.count, fun i => (r.rep i).val, fun i => (r.rep i).property, r.distinct,
    fun x hx => r.covers ⟨x, hx⟩⟩⟩

end Langlands.BaseChange.Unitary

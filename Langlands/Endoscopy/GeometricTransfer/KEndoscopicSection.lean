import Langlands.Endoscopy.GeometricTransfer.KSourceSection

/-! # Endoscopic sections from the action on the smaller torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {E : EndoscopicDatum L α}
  {T : X.MatrixTorus L}

/-- Endoscopic representatives over the complex subgroup and the odd generator,
with actions prescribed only on the torus of fixed cocharacters. -/
structure Generators (T : X.MatrixTorus L) (E : EndoscopicDatum L α) where
  mem : ∀ x, T.fixed x ∈ E.dual
  a : ℂˣ →* ComplexGL L.n
  continuous : Continuous a
  even : ∀ z, (a z, ι z) ∈ E.group
  commute : ∀ z x, a z * T.fixed x = T.fixed x * a z
  j : ComplexGL L.n
  odd : (j, ω) ∈ E.group
  action : ∀ x, j * T.fixed x = T.fixed (x.comp X.fixedForms.τ) * j
  swap : ∀ z, j * a z = a (star z) * j

private theorem in_dual {g : ComplexGL L.n} (hg : g ∈ E.dual) :
    g ∈ L.dual ∧ E.s * g = g * E.s := by
  change g ∈ {v | MonoidHom.inl (ComplexGL L.n) RealWeil v ∈ E.group} at hg
  rw [E.dual_eq] at hg
  have h := connectedComponentIn_subset _ _ hg
  exact h

private theorem centralizes (H : T.Regular) {g : ComplexGL L.n} (hg : g ∈ L.dual)
    (hc : ∀ x, g * T.fixed x = T.fixed x * g) : ∀ x, g * T.u x = T.u x * g := by
  obtain ⟨y, rfl⟩ := H.centralizer g hg (fun m hm z => hc (angularPoint
    (⟨m, (X.fixed_iff T.θ T.difference m).mpr hm⟩ : X.q.ker) z))
  intro x
  rw [← map_mul, mul_comm y x, map_mul]

namespace Generators
variable (S : T.Generators E) (H : T.Regular) (R : ReferenceSection L P.source T.u T.θ)
include S H in
theorem twist (x : ComplexDual M) : E.s * T.u x = T.u (dualMap T.θ x) * E.s := by
  have hc := centralizes H E.s_mem (by
    intro y
    have h : Commute L.twist (T.fixed y) := T.fixed_twist y
    rw [mul_assoc, h.inv_left.eq, ← mul_assoc, (in_dual (S.mem y)).2, mul_assoc])
  calc
    _ = E.s * L.twist⁻¹ * (L.twist * T.u x) := by rw [mul_assoc, inv_mul_cancel_left]
    _ = _ := by rw [T.twist, ← mul_assoc, hc, mul_assoc, inv_mul_cancel_right]

include H R in
private theorem extend_action (w : RealWeil) (g : ComplexGL L.n) (hg : (g, w) ∈ E.group)
    (h : ∀ x, g * T.fixed x = T.u (P.source.dualAction w (dualMap X.q.ker.subtype x)) * g)
    (x : ComplexDual M) : g * T.u x = T.u (P.source.dualAction w x) * g := by
  have hm : (R.n w)⁻¹ * g ∈ L.dual := by
    have e := L.group.mul_mem (L.group.inv_mem (R.mem w)) (E.le hg)
    change (_, w⁻¹ * w) ∈ L.group at e
    rw [inv_mul_cancel] at e; exact e
  have hc := centralizes H hm (by
    intro y
    rw [mul_assoc, h, inv_mul_eq_iff_eq_mul, ← mul_assoc, fixed, MonoidHom.comp_apply, R.action]
    simp only [mul_assoc, mul_inv_cancel_left]) x
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, R.action, mul_assoc, mul_inv_cancel_left] at hc
  exact hc

include H R in
theorem even_action (z : ℂˣ) (x : ComplexDual M) : S.a z * T.u x = T.u x * S.a z := by
  have e := extend_action H R _ _ (S.even z) (by
    intro y; rw [Characters.dualAction_complex]; exact S.commute z y) x
  rw [Characters.dualAction_complex] at e; exact e

include H R in
theorem odd_action (x : ComplexDual M) : S.j * T.u x = T.u (dualMap P.source.τ x) * S.j := by
  have e := extend_action H R _ _ S.odd (by
    intro y; rw [Characters.dualAction_j]; exact S.action y) x
  rw [Characters.dualAction_j] at e; exact e

/-- The square discrepancy belongs to the endoscopic dual and centralizes the smaller torus. -/
theorem square : S.j * S.j * (S.a (-1))⁻¹ ∈ E.dual ∧
    ∀ x, S.j * S.j * (S.a (-1))⁻¹ * T.fixed x = T.fixed x * (S.j * S.j * (S.a (-1))⁻¹) := by
  constructor
  · have h := E.group.mul_mem (E.group.mul_mem S.odd S.odd) (E.group.inv_mem (S.even (-1)))
    change (_, ω * ω * (ι (-1))⁻¹) ∈ E.group at h
    rw [RealWeil.j_sq, mul_inv_cancel] at h; exact h
  intro x
  have h : Commute (S.a (-1)) (T.fixed x) := S.commute _ _
  have e : (x.comp X.fixedForms.τ).comp X.fixedForms.τ = x :=
    MonoidHom.ext fun q => congrArg x (X.fixedForms.involutive q)
  rw [mul_assoc, h.inv_left.eq, ← mul_assoc, mul_assoc S.j S.j, S.action, ← mul_assoc,
    S.action, e, mul_assoc, mul_assoc, mul_assoc]

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
include S H in
theorem maximal_of_free [Module.Free ℤ (Additive B)] (g : ComplexGL L.n) (hg : g ∈ E.dual)
    (hc : ∀ x, g * T.fixed x = T.fixed x * g) : g ∈ T.fixed.range := by
  obtain ⟨hd, hs⟩ := in_dual hg
  have h := centralizes H hd hc
  apply T.fixed_of_commute H g hd h
  obtain ⟨x, rfl⟩ := H.centralizer g hd (fun _ _ _ => h _)
  rw [T.twist, T.inj (mul_right_cancel ((S.twist H x).symm.trans hs))]

include S H R in
theorem normalizing
    (hmax : ∀ g ∈ E.dual, (∀ x, g * T.fixed x = T.fixed x * g) → g ∈ T.fixed.range) :
    ∃ U : NormalizingSection E P.source, U.torus = T.u ∧ U.θ = T.θ ∧ U.TorusChart := by
  obtain ⟨c, hc, hm, ha⟩ := T.lift S.a S.j S.continuous (S.even_action H R)
    (S.odd_action H R) S.swap (hmax _ S.square.1 S.square.2)
    (fun w g => (g, w) ∈ E.group) (fun _ _ _ _ => E.group.mul_mem) S.mem S.even S.odd
  let U : NormalizingSection E P.source :=
    ⟨T.u, T.continuous, T.dual, c, hc, hm, ha, T.θ, S.twist H⟩
  exact ⟨U, rfl, rfl, T.inj, H.centralizer, H.coordinate⟩

end Generators
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus

import Langlands.Endoscopy.GeometricTransfer.KWeilDual

/-! # Pairing by integral forms on real character presentations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup M]
  {D : Coordinates conjugation A B} {P : Presentation D M}
  {x x' : P.CocyclesInput} {y : P.WeilInput}

namespace Logs
variable (s : P.Logs x)

/-- Evaluate the degree-one dual point on the first integral form and the Weil
cocycle at the odd element on the second. -/
def eval (z : P.WeilInput) : ℂˣ := z.2 s.l * z.1 ω s.t

theorem eval_eq (u : P.Logs x) (hy : P.weilDual.IsCycle y) : u.eval y = s.eval y := by
  obtain ⟨k, h, hl, ht⟩ := s.change u
  rw [eval, eval, hl, ht, map_mul, map_div, map_mul, map_mul, map_mul,
    weil_differential hy, mul_assoc _ (y.1 ω h), weil_norm hy]
  rw [mul_one, mul_mul_mul_comm, mul_comm (y.2 k)⁻¹, ← div_eq_mul_inv, div_mul_div_cancel, div_self',
    mul_one]

theorem eval_mul (u : P.Logs x') (y : P.WeilInput) :
    (s.mul u).eval y = s.eval y * u.eval y := by
  change y.2 (s.l * u.l) * y.1 ω (s.t * u.t) = _
  rw [map_mul, map_mul, mul_mul_mul_comm]
  rfl

theorem mul_eval (y z : P.WeilInput) : s.eval (y * z) = s.eval y * s.eval z := by
  change y.2 s.l * z.2 s.l * (y.1 ω s.t * z.1 ω s.t) = _
  rw [mul_mul_mul_comm]
  rfl

theorem eval_boundary (u : ComplexDual P.r.ker) : s.eval (P.weilDual.boundary u) = 1 := by
  change u (s.l.comp P.r.ker.subtype) * ((u s.t)⁻¹ * P.relations.dualAction ω u s.t) = 1
  rw [s.compatible, map_div, Characters.dualAction_j, dualMap_apply]
  rw [mul_comm (u s.t)⁻¹, ← div_eq_mul_inv, div_mul_div_cancel, div_self']

end Logs

variable (P) [Module.Free ℤ (Additive M)] [Module.Free ℤ (Additive P.r.ker)]

open Classical in
/-- Evaluate on cycles using any logarithms. -/
def logValue (x : P.CocyclesInput) (y : P.WeilInput) : ℂˣ :=
  if hx : P.geometric.IsCycle x then (logs_nonempty hx).some.eval y else 1

theorem logValue_eq (s : P.Logs x) (hx : P.geometric.IsCycle x) (hy : P.weilDual.IsCycle y) :
    P.logValue x y = s.eval y := by
  rw [logValue, dite_eq_left hx, s.eval_eq _ hy]

/-- The locally constant real dual pairing obtained from integral forms. -/
def logPairing : TorusComplex.Pairing P.geometric P.weilDual where
  pair := P.logValue
  mul_left x x' y hx hx' h hy := by
    obtain ⟨s⟩ := logs_nonempty hx
    obtain ⟨u⟩ := logs_nonempty hx'
    rw [P.logValue_eq (s.mul u) h hy, P.logValue_eq s hx hy, P.logValue_eq u hx' hy, s.eval_mul]
  mul_right x y z hx hy hz h := by
    obtain ⟨s⟩ := logs_nonempty hx
    rw [P.logValue_eq s hx h, P.logValue_eq s hx hy, P.logValue_eq s hx hz, s.mul_eval]
  change_left x y a hx hy h := by
    obtain ⟨s⟩ := logs_nonempty hx
    obtain ⟨u, hl, ht⟩ := P.boundary_logs a
    have hu : u.eval y = 1 := by rw [Logs.eval, hl, ht, map_one, map_one, one_mul]
    rw [P.logValue_eq (s.mul u) h hy, P.logValue_eq s hx hy, s.eval_mul, hu, mul_one]
  change_right x y a hx hy h := by
    obtain ⟨s⟩ := logs_nonempty hx
    rw [P.logValue_eq s hx h, P.logValue_eq s hx hy, s.mul_eval, s.eval_boundary, mul_one]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation

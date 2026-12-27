import Langlands.Endoscopy.GeometricTransfer.KArrowLogs

/-! # Real torus complex pairing with the complex-unit contribution -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open Langlands.Weil.Archimedean Principal
local notation "ω" => RealWeil.j
variable {M N : Type} [CommGroup M] [CommGroup N]
  {P : Arrow M N} {x x' : X M N} {y z : Y M N}

private theorem correction (c : ℂˣ →* ComplexDual N) (h : ZForm N) :
    c (-1) h * c (-1) h = 1 := by
  change (c (-1) * c (-1)) h = 1
  rw [← map_mul, neg_mul_neg, one_mul, map_one, MonoidHom.one_apply]

variable [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

namespace Logs
variable (s : P.Logs x)

/-- Evaluation with the contribution of the restriction to complex units. -/
def eval (hy : P.dual.IsCycle y) : ℂˣ := y.2 s.l * y.1 ω s.t * contract (restrict hy) s.v

theorem eval_eq (r : P.Logs x) (hy : P.dual.IsCycle y) : r.eval hy = s.eval hy := by
  obtain ⟨k, h, hl, ht, hg⟩ := s.change r
  have e : y.2 r.l * y.1 ω r.t = y.2 s.l * y.1 ω s.t * restrict hy (-1) h := by
    rw [hl, ht, map_mul, map_div, map_mul, map_mul, map_mul,
      differential hy, mul_assoc _ (y.1 ω h), norm hy, mul_mul_mul_comm]
    rw [← mul_assoc (y.2 k / _), mul_comm (y.2 k)⁻¹, ← div_eq_mul_inv, div_mul_div_cancel,
      div_self', one_mul]
  rw [eval, eval, e, v, hg, contract_change, mul_mul_mul_comm, correction, mul_one]
  rfl

theorem eval_mul (r : P.Logs x') (hy : P.dual.IsCycle y) :
    (s.mul r).eval hy = s.eval hy * r.eval hy := by
  change y.2 (s.l * r.l) * y.1 ω (s.t * r.t) *
    contract (restrict hy) (halfPoint (x.2 * x'.2) (s.g * r.g)) = _
  rw [map_mul, map_mul, halfPoint_mul, map_mul, mul_mul_mul_comm (y.2 s.l), mul_mul_mul_comm]
  rfl

theorem mul_eval (hy : P.dual.IsCycle y) (hz : P.dual.IsCycle z)
    (h : P.dual.IsCycle (y * z)) : s.eval h = s.eval hy * s.eval hz := by
  change y.2 s.l * z.2 s.l * (y.1 ω s.t * z.1 ω s.t) * contract (restrict h) s.v = _
  rw [restrict_mul hy hz, contract_mul, mul_mul_mul_comm (y.2 s.l), mul_mul_mul_comm]
  rfl

theorem eval_boundary (hy : P.dual.IsCycle y) (a : ComplexDual N)
    (h : P.dual.IsCycle (y * P.dual.boundary a)) : s.eval h = s.eval hy := by
  change y.2 s.l * a (s.l.comp P.p) * (y.1 ω s.t * ((a s.t)⁻¹ * P.target.dualAction ω a s.t)) *
    contract (restrict h) s.v = _
  rw [restrict_boundary hy, s.compatible, map_div, Characters.dualAction_j, dualMap_apply,
    mul_mul_mul_comm (y.2 s.l), mul_comm (a s.t)⁻¹, ← div_eq_mul_inv, div_mul_div_cancel,
    div_self', mul_one]
  rfl

end Logs

variable (P) [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

open Classical in
def value (x : X M N) (y : Y M N) : ℂˣ :=
  if h : P.geometric.IsCycle x ∧ P.dual.IsCycle y then
    (logs_nonempty h.1).some.eval h.2 else 1

omit [Module.Finite ℤ (Additive M)] in
theorem value_eq (s : P.Logs x) (hx : P.geometric.IsCycle x) (hy : P.dual.IsCycle y) :
    P.value x y = s.eval hy := by
  rw [value, dite_eq_left (And.intro hx hy)]
  exact s.eval_eq _ hy

/-- The pairing on the real geometric and Weil complexes of an equivariant
homomorphism of finite free character groups. -/
def pairing : TorusComplex.Pairing P.geometric P.dual where
  pair := P.value
  mul_left x x' y hx hx' h hy := by
    obtain ⟨s⟩ := logs_nonempty hx
    obtain ⟨r⟩ := logs_nonempty hx'
    rw [P.value_eq (s.mul r) h hy, P.value_eq s hx hy, P.value_eq r hx' hy, s.eval_mul]
  mul_right x y z hx hy hz h := by
    obtain ⟨s⟩ := logs_nonempty hx
    rw [P.value_eq s hx h, P.value_eq s hx hy, P.value_eq s hx hz, s.mul_eval hy hz]
  change_left x y a hx hy h := by
    obtain ⟨s⟩ := logs_nonempty hx
    obtain ⟨r, hl, ht, f, hf⟩ := P.boundary_logs a
    have hr : r.eval hy = 1 := by
      rw [Logs.eval, hl, ht, map_one, map_one, one_mul, one_mul, Logs.v, hf]
      exact contract_restriction hy (halfPoint a f)
    rw [P.value_eq (s.mul r) h hy, P.value_eq s hx hy, s.eval_mul, hr, mul_one]
  change_right x y a hx hy h := by
    obtain ⟨s⟩ := logs_nonempty hx
    rw [P.value_eq s hx h, P.value_eq s hx hy, s.eval_boundary hy]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow

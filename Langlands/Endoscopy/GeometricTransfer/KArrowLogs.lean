import Langlands.Endoscopy.GeometricTransfer.KPolarLift

/-! # The integral forms and square roots of a general real torus cycle -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open SimultaneousTransfer
local notation "σ" => conjugation
variable {M N : Type} [CommGroup M] [CommGroup N] (P : Arrow M N)

/-- A logarithm for each phase and the two integral forms obtained by taking
its total differential. -/
structure Logs (x : X M N) where
  f : RForm M
  g : RForm N
  l : ZForm M
  t : ZForm N
  hf : ∀ m, period (f m) = phase (x.1 σ m)
  hg : ∀ n, period (g n) = phase (x.2 n)
  hl : ∀ m, integral l m = f m / f (P.source.τ m)
  ht : ∀ n, integral t n = f (P.p n) * g n * g (P.target.τ n)

variable {P} {x y : X M N}

theorem cocycle_one (hx : P.geometric.IsCycle x) : x.1 1 = 1 := by
  have h := hx.2.1 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one (x.1 1)).symm)

theorem cocycle_norm (hx : P.geometric.IsCycle x) (m : M) :
    x.1 σ m * bar (x.1 σ (P.source.τ m)) = 1 := by
  have h := hx.2.1 σ σ
  rw [conjugation_mul, cocycle_one hx] at h
  have he := DFunLike.congr_fun h.symm m
  change x.1 σ m * P.source.points σ (x.1 σ) m = 1 at he
  rwa [P.source.points_apply] at he

private theorem phase_invariant (hx : P.geometric.IsCycle x) (m : M) :
    phase (x.1 σ m) = phase (x.1 σ (P.source.τ m)) := by
  have he := congrArg phase (cocycle_norm hx m)
  rw [map_mul, phase_bar, map_one, mul_inv_eq_one] at he
  exact he

private theorem phase_relation (hx : P.geometric.IsCycle x) (n : N) :
    phase (x.1 σ (P.p n)) * phase (x.2 n) * phase (x.2 (P.target.τ n)) = 1 := by
  have h := DFunLike.congr_fun (hx.2.2 σ) n
  change x.1 σ (P.p n) = (x.2 n)⁻¹ * P.target.points σ x.2 n at h
  rw [h, P.target.points_apply, map_mul, map_inv, phase_bar,
    mul_right_comm _ _ (phase (x.2 n)), inv_mul_cancel, one_mul, inv_mul_cancel]

theorem logs_nonempty [Module.Free ℤ (Additive M)] [Module.Free ℤ (Additive N)]
    (hx : P.geometric.IsCycle x) : Nonempty (P.Logs x) := by
  obtain ⟨f, hf⟩ := exists_log (x.1 σ)
  obtain ⟨g, hg⟩ := exists_log x.2
  obtain ⟨l, hl⟩ := exists_integral (f / f.comp P.source.τ) (by
    intro m
    rw [MonoidHom.div_apply, MonoidHom.comp_apply, map_div, hf, hf,
      phase_invariant hx m, div_self'])
  obtain ⟨t, ht⟩ := exists_integral (f.comp P.p * g * g.comp P.target.τ) (by
    intro n
    change period (f (P.p n) * g n * g (P.target.τ n)) = 1
    rw [map_mul, map_mul, hf, hg, hg]
    exact phase_relation hx n)
  exact ⟨⟨f, g, l, t, hf, hg, DFunLike.congr_fun hl, DFunLike.congr_fun ht⟩⟩

namespace Logs
variable (s : P.Logs x)

def u := halfPoint (x.1 σ) s.f

def v := halfPoint x.2 s.g

theorem u_sq : s.u * s.u = x.1 σ := MonoidHom.ext fun m => polarLift_square (s.hf m)

theorem v_sq : s.v * s.v = x.2 := MonoidHom.ext fun n => polarLift_square (s.hg n)

theorem u_norm (hx : P.geometric.IsCycle x) :
    s.u * P.source.points σ s.u = signPoint s.l := by
  apply MonoidHom.ext
  intro m
  rw [MonoidHom.mul_apply, P.source.points_apply]
  change polarLift (x.1 σ m) (s.f m) * bar (polarLift (x.1 σ (P.source.τ m)) (s.f (P.source.τ m))) = _
  rw [← polarLift_bar, ← polarLift_mul, cocycle_norm hx, ← div_eq_mul_inv, ← s.hl, polarLift_integral]

theorem v_relation (hx : P.geometric.IsCycle x) :
    s.u.comp P.p * s.v / P.target.points σ s.v = signPoint s.t := by
  apply MonoidHom.ext
  intro n
  have h := DFunLike.congr_fun (hx.2.2 σ) n
  change x.1 σ (P.p n) = (x.2 n)⁻¹ * P.target.points σ x.2 n at h
  rw [P.target.points_apply] at h
  rw [MonoidHom.div_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, P.target.points_apply]
  change polarLift (x.1 σ (P.p n)) (s.f (P.p n)) * polarLift (x.2 n) (s.g n) /
    bar (polarLift (x.2 (P.target.τ n)) (s.g (P.target.τ n))) = _
  rw [← polarLift_bar, ← polarLift_mul, ← polarLift_div, h, mul_comm (x.2 n)⁻¹,
    inv_mul_cancel_right, div_self',
    div_inv_eq_mul, ← s.ht, polarLift_integral]

theorem anti : s.l.comp P.source.τ = s.l⁻¹ := by
  apply integral_injective
  rw [integral_comp, map_inv]
  apply MonoidHom.ext
  intro m
  rw [MonoidHom.comp_apply, MonoidHom.inv_apply, s.hl, s.hl, P.source.involutive, inv_div]

theorem compatible : s.l.comp P.p = s.t / s.t.comp P.target.τ := by
  apply integral_injective
  rw [integral_comp, map_div, integral_comp]
  apply MonoidHom.ext
  intro n
  simp only [MonoidHom.comp_apply, MonoidHom.div_apply, s.hl, s.ht,
    P.equivariant, P.target.involutive n]
  rw [mul_right_comm (s.f (P.source.τ (P.p n))), mul_div_mul_right_eq_div, mul_div_mul_right_eq_div]

/-- Logarithms for a product can be added. -/
def mul (u : P.Logs y) : P.Logs (x * y) where
  f := s.f * u.f
  g := s.g * u.g
  l := s.l * u.l
  t := s.t * u.t
  hf m := by simp only [Prod.fst_mul, Pi.mul_apply, MonoidHom.mul_apply, map_mul, s.hf, u.hf]
  hg n := by simp only [Prod.snd_mul, MonoidHom.mul_apply, map_mul, s.hg, u.hg]
  hl m := by simp only [map_mul, MonoidHom.mul_apply, s.hl, u.hl, div_mul_div_comm]
  ht n := by simp only [map_mul, MonoidHom.mul_apply, s.ht, u.ht]; ac_rfl

theorem change (u : P.Logs x) : ∃ (k : ZForm M) (h : ZForm N),
    u.l = s.l * (k / k.comp P.source.τ) ∧
    u.t = s.t * (k.comp P.p * h * h.comp P.target.τ) ∧
    u.g = s.g * integral h := by
  obtain ⟨k, hk⟩ := log_difference (fun m => (u.hf m).trans (s.hf m).symm)
  obtain ⟨h, hh⟩ := log_difference (fun n => (u.hg n).trans (s.hg n).symm)
  refine ⟨k, h, integral_injective ?_, integral_injective ?_, hh⟩
  · apply MonoidHom.ext
    intro m
    simp only [map_mul, map_div, integral_comp, MonoidHom.comp_apply, MonoidHom.mul_apply,
      MonoidHom.div_apply, u.hl, s.hl, hk, div_mul_div_comm]
  · apply MonoidHom.ext
    intro n
    simp only [map_mul, integral_comp, MonoidHom.comp_apply, MonoidHom.mul_apply,
      u.ht, s.ht, hk, hh]
    rw [mul_mul_mul_comm (s.f (P.p n)) (integral k (P.p n)), mul_mul_mul_comm]

end Logs

theorem boundary_logs [Module.Free ℤ (Additive M)] (P : Arrow M N) (a : M →* ℂˣ) :
    ∃ s : P.Logs (P.geometric.boundary a), s.l = 1 ∧ s.t = 1 ∧
      ∃ f : RForm M, s.g = f.comp P.p := by
  obtain ⟨f, hf⟩ := exists_log a
  refine ⟨⟨(f * f.comp P.source.τ)⁻¹, f.comp P.p, 1, 1, ?_, ?_, ?_, ?_⟩, rfl, rfl, f, rfl⟩
  · intro m
    change period ((f m * f (P.source.τ m))⁻¹) = phase ((a m)⁻¹ * P.source.points σ a m)
    rw [P.source.points_apply, map_inv, map_mul, hf, hf, map_mul, map_inv, phase_bar, mul_inv]
  · intro n; exact hf (P.p n)
  · intro m
    simp only [map_one, MonoidHom.one_apply, MonoidHom.inv_apply, MonoidHom.mul_apply,
      MonoidHom.comp_apply, P.source.involutive m, mul_comm (f (P.source.τ m)), div_self']
  · intro n
    rw [map_one, MonoidHom.one_apply]
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, P.equivariant]
    change 1 = (f (P.p n) * f (P.source.τ (P.p n)))⁻¹ * f (P.p n) * f (P.source.τ (P.p n))
    rw [mul_assoc, inv_mul_cancel]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow

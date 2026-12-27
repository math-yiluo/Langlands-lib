import Langlands.Endoscopy.GeometricTransfer.KLogLifts

/-! # Integral forms attached to logarithms of a real geometric cycle -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation
open SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
local notation "σ" => conjugation
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup M]
  {D : Coordinates conjugation A B} (P : Presentation D M)

abbrev CocyclesInput := (Γ → M →* ℂˣ) × (P.r.ker →* ℂˣ)

/-- A logarithm for each phase and the two integral forms obtained by taking
its total differential. -/
structure Logs (x : P.CocyclesInput) where
  f : RForm M
  g : RForm P.r.ker
  l : ZForm M
  t : ZForm P.r.ker
  hf : ∀ m, period (f m) = phase (x.1 σ m)
  hg : ∀ n, period (g n) = phase (x.2 n)
  hl : ∀ m, integral l m = f m / f (P.source.τ m)
  ht : ∀ n, integral t n = f n.val * g n * g (P.relations.τ n)

variable {P} {x y : P.CocyclesInput}

private theorem phase_invariant (hx : P.geometric.IsCycle x) (m : M) :
    phase (x.1 σ m) = phase (x.1 σ (P.source.τ m)) := by
  have h1 : x.1 1 = 1 := by
    have h := hx.2.1 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    exact mul_left_cancel (h.symm.trans (mul_one (x.1 1)).symm)
  have h := hx.2.1 σ σ
  rw [conjugation_mul, h1] at h
  have he := congrArg phase (DFunLike.congr_fun h.symm m)
  change phase (x.1 σ m * P.source.points σ (x.1 σ) m) = phase 1 at he
  rw [P.source.points_apply, map_mul, phase_bar, map_one, mul_inv_eq_one] at he
  exact he

private theorem phase_relation (hx : P.geometric.IsCycle x) (n : P.r.ker) :
    phase (x.1 σ n.val) * phase (x.2 n) * phase (x.2 (P.relations.τ n)) = 1 := by
  have h := DFunLike.congr_fun (hx.2.2 σ) n
  change x.1 σ n.val = (x.2 n)⁻¹ * P.relations.points σ x.2 n at h
  rw [h, P.relations.points_apply, map_mul, map_inv, phase_bar,
    mul_right_comm _ _ (phase (x.2 n)), inv_mul_cancel, one_mul, inv_mul_cancel]

theorem logs_nonempty [Module.Free ℤ (Additive M)] [Module.Free ℤ (Additive P.r.ker)]
    (hx : P.geometric.IsCycle x) : Nonempty (P.Logs x) := by
  obtain ⟨f, hf⟩ := exists_log (x.1 σ)
  obtain ⟨g, hg⟩ := exists_log x.2
  obtain ⟨l, hl⟩ := exists_integral (f / f.comp P.source.τ) (by
    intro m
    rw [MonoidHom.div_apply, MonoidHom.comp_apply, map_div, hf, hf,
      phase_invariant hx m, div_self'])
  obtain ⟨t, ht⟩ := exists_integral (f.comp P.r.ker.subtype * g * g.comp P.relations.τ) (by
    intro n
    change period (f n.val * g n * g (P.relations.τ n)) = 1
    rw [map_mul, map_mul, hf, hg, hg]
    exact phase_relation hx n)
  exact ⟨⟨f, g, l, t, hf, hg, DFunLike.congr_fun hl, DFunLike.congr_fun ht⟩⟩

namespace Logs
variable (s : P.Logs x)

theorem compatible : s.l.comp P.r.ker.subtype = s.t / s.t.comp P.relations.τ := by
  apply integral_injective
  rw [integral_comp, map_div, integral_comp]
  apply MonoidHom.ext
  intro n
  simp only [MonoidHom.comp_apply, MonoidHom.div_apply, s.hl, s.ht,
    Subgroup.subtype_apply, P.relations.involutive n]
  change s.f n.val / s.f (P.source.τ n.val) = s.f n.val * s.g n * s.g (P.relations.τ n) /
    (s.f (P.source.τ n.val) * s.g (P.relations.τ n) * s.g n)
  rw [mul_right_comm (s.f (P.source.τ n.val)), mul_div_mul_right_eq_div, mul_div_mul_right_eq_div]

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

theorem change (u : P.Logs x) : ∃ (k : ZForm M) (h : ZForm P.r.ker),
    u.l = s.l * (k / k.comp P.source.τ) ∧
    u.t = s.t * (k.comp P.r.ker.subtype * h * h.comp P.relations.τ) := by
  obtain ⟨k, hk⟩ := log_difference (fun m => (u.hf m).trans (s.hf m).symm)
  obtain ⟨h, hh⟩ := log_difference (fun n => (u.hg n).trans (s.hg n).symm)
  refine ⟨k, h, integral_injective ?_, integral_injective ?_⟩
  · apply MonoidHom.ext
    intro m
    simp only [map_mul, map_div, integral_comp, MonoidHom.comp_apply, MonoidHom.mul_apply,
      MonoidHom.div_apply, u.hl, s.hl, hk, div_mul_div_comm]
  · apply MonoidHom.ext
    intro n
    simp only [map_mul, integral_comp, MonoidHom.comp_apply, MonoidHom.mul_apply,
      Subgroup.subtype_apply, u.ht, s.ht, hk, hh]
    rw [mul_mul_mul_comm (s.f n.val) (integral k n.val), mul_mul_mul_comm]

end Logs

theorem boundary_logs [Module.Free ℤ (Additive M)] (P : Presentation D M) (a : M →* ℂˣ) :
    ∃ s : P.Logs (P.geometric.boundary a), s.l = 1 ∧ s.t = 1 := by
  obtain ⟨f, hf⟩ := exists_log a
  refine ⟨⟨(f * f.comp P.source.τ)⁻¹, f.comp P.r.ker.subtype, 1, 1, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro m
    change period ((f m * f (P.source.τ m))⁻¹) = phase ((a m)⁻¹ * P.source.points σ a m)
    rw [P.source.points_apply, map_inv, map_mul, hf, hf, map_mul, map_inv, phase_bar, mul_inv]
  · intro n; exact hf n.val
  · intro m
    simp only [map_one, MonoidHom.one_apply, MonoidHom.inv_apply, MonoidHom.mul_apply,
      MonoidHom.comp_apply, P.source.involutive m, mul_comm (f (P.source.τ m)), div_self']
  · intro n
    rw [map_one, MonoidHom.one_apply]
    change 1 = (f n.val * f (P.source.τ n.val))⁻¹ * f n.val * f (P.source.τ n.val)
    rw [mul_assoc, inv_mul_cancel]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation

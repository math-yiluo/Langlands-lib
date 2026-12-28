import Langlands.Endoscopy.GeometricTransfer.KArrowPairing
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Smooth variation of the real torus complex pairing -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open Langlands.Weil.Archimedean SimultaneousTransfer Contraction
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous character of a real vector group is the exponential of a
continuous real-linear form. -/
theorem character_log (f : E → ℂˣ) (hc : Continuous f)
    (ha : ∀ u v, f (u + v) = f u * f v) :
    ∃ L : E →L[ℝ] ℂ, ∀ v, Complex.exp (L v) = (f v : ℂ) := by
  have h0 : f 0 = 1 := mul_left_cancel ((ha 0 0).symm.trans (by rw [zero_add, mul_one]))
  let g : C(E, ℂ) := ⟨fun v => f v, Units.continuous_val.comp hc⟩
  obtain ⟨l, ⟨hl, he⟩, hu⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    g (show Complex.exp 0 = g 0 by change _ = (f 0 : ℂ); rw [h0, Units.val_one, Complex.exp_zero])
    (fun v => (f v).ne_zero)
  have hh (v : E) : Complex.exp (l v) = (f v : ℂ) := congrFun he v
  have h (u v : E) : l (u + v) = l u + l v := by
    let k : C(E, ℂ) := ⟨fun w => l (u + w) - l u, by fun_prop⟩
    have hk : k = l := by
      apply hu
      refine ⟨by change l (u + 0) - l u = 0; simp, funext fun w => ?_⟩
      change Complex.exp (l (u + w) - l u) = (f w : ℂ)
      rw [Complex.exp_sub, hh, hh, ha, Units.val_mul, mul_div_cancel_left₀ _ (f u).ne_zero]
    have hv : l (u + v) - l u = l v := DFunLike.congr_fun hk v
    exact (sub_eq_iff_eq_add'.mp hv)
  let a : E →+ ℂ := ⟨⟨l, hl⟩, h⟩
  exact ⟨a.toRealLinearMap l.continuous, hh⟩

variable {M N : Type} [CommGroup M] [CommGroup N] {P : Arrow M N}
  {x : X M N} {y : Y M N}

/-- A vector group varying the point coordinate, with trivial cochain. -/
structure PointFlow (P : Arrow M N) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  point : E → N →* ℂˣ
  add : ∀ u v, point (u + v) = point u * point v
  continuous : ∀ n, Continuous fun u => point u n
  cycle : ∀ u, P.geometric.IsCycle (1, point u)

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

omit [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)] [Module.Finite ℤ (Additive N)] in
private theorem point_logs (b : N →* ℂˣ) (hb : P.geometric.IsCycle (1, b)) :
    ∃ s : P.Logs (1, b), s.l = 1 := by
  obtain ⟨g, hg⟩ := exists_log b
  obtain ⟨t, ht⟩ := exists_integral (g * g.comp P.target.τ) (by
    intro n
    have he := DFunLike.congr_fun (hb.2.2 conjugation) n
    change 1 = (b n)⁻¹ * P.target.points conjugation b n at he
    rw [P.target.points_apply, eq_inv_mul_iff_mul_eq, mul_one] at he
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, hg, hg, he, phase_bar, inv_mul_cancel])
  refine ⟨⟨1, g, 1, t, fun m => ?_, hg, fun m => ?_, fun n => ?_⟩, rfl⟩
  · change period 1 = phase 1
    rw [map_one, map_one]
  · simp
  · rw [ht, MonoidHom.one_apply, one_mul]; rfl

/-- The two integral corrections disappear after taking the fourth power. -/
theorem point_fourth (b : N →* ℂˣ) (hb : P.geometric.IsCycle (1, b)) (hy : P.dual.IsCycle y) :
    P.pairing.pair (1, b) y ^ 4 = contract (restrict hy) b ^ 2 := by
  obtain ⟨s, hs⟩ := point_logs b hb
  have ht := s.compatible
  rw [hs, MonoidHom.one_comp, eq_comm, div_eq_one] at ht
  have hj := norm hy s.t
  rw [← ht] at hj
  have hc : (restrict hy (-1) s.t) ^ 2 = 1 := by
    rw [sq]
    change (restrict hy (-1) * restrict hy (-1)) s.t = 1
    rw [← map_mul, neg_mul_neg, one_mul, map_one, MonoidHom.one_apply]
  change P.value _ _ ^ 4 = _
  rw [P.value_eq s hb hy, Logs.eval, hs, map_one, one_mul, show 4 = 2 * 2 from rfl,
    pow_mul, mul_pow, sq (y.1 RealWeil.j s.t), hj, sq (contract _ s.v), ← map_mul, s.v_sq,
    mul_pow, hc, one_mul]

omit [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
    [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)] in
theorem geometric_mul {z : X M N} (hx : P.geometric.IsCycle x) (hz : P.geometric.IsCycle z) :
    P.geometric.IsCycle (x * z) := by
  refine ⟨IsLocallyConstant.mul hx.1 hz.1, fun g h => ?_, fun g => ?_⟩
  · change x.1 (g * h) * z.1 (g * h) = x.1 g * z.1 g * P.geometric.act₀ g (x.1 h * z.1 h)
    erw [hx.2.1, hz.2.1, map_mul, mul_mul_mul_comm]
  · change P.geometric.d (x.1 g * z.1 g) = (x.2 * z.2)⁻¹ * P.geometric.act₁ g (x.2 * z.2)
    erw [map_mul, hx.2.2, hz.2.2, map_mul, mul_inv, mul_mul_mul_comm]

namespace PointFlow
variable (F : P.PointFlow E)

theorem pairing_eq (hy : P.dual.IsCycle y) (u : E) :
    P.pairing.pair (1, F.point u) y = contract (restrict hy) (F.point ((2 : ℝ)⁻¹ • u)) := by
  have h (v : E) : P.pairing.pair (1, F.point (v + v)) y =
      P.pairing.pair (1, F.point v) y ^ 2 := by
    have he : ((1, F.point (v + v)) : X M N) = (1, F.point v) * (1, F.point v) :=
      Prod.ext (one_mul (1 : GaloisSide ℝ → M →* ℂˣ)).symm (F.add v v)
    rw [sq, he]
    exact P.pairing.mul_left _ _ _ (F.cycle v) (F.cycle v) (he ▸ F.cycle (v + v)) hy
  have h2 (u : E) : (2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • u = u := by
    rw [← two_smul ℝ, smul_inv_smul₀ (by norm_num)]
  generalize hu : (2 : ℝ)⁻¹ • u = v
  have hv : v + v = u := hu ▸ h2 u
  let w := (2 : ℝ)⁻¹ • v
  have hw : w + w = v := h2 v
  rw [← hv, h, ← hw, h, ← pow_mul, point_fourth _ (F.cycle w) hy, F.add w w, map_mul, sq]

omit [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)] in
theorem continuous_contract (hy : P.dual.IsCycle y) :
    Continuous fun u => contract (restrict hy) (F.point u) := by
  change Continuous fun u => ∏ i : Index N, restrict hy (F.point u (vector N i)) (coord N i)
  refine continuous_finsetProd _ fun i _ => ?_
  exact (hy.1 (coord N i)).comp (RealWeil.ofComplex.continuous.comp (F.continuous _))

theorem exists_form (hy : P.dual.IsCycle y) : ∃ L : E →L[ℝ] ℂ,
    ∀ u, Complex.exp (L u) = (P.pairing.pair (1, F.point u) y : ℂ) := by
  apply character_log
  · simp_rw [F.pairing_eq hy]
    exact (F.continuous_contract hy).comp (continuous_const.smul continuous_id)
  · intro u v
    rw [F.pairing_eq hy, F.pairing_eq hy, F.pairing_eq hy, smul_add, F.add, map_mul]

/-- A fixed base cycle contributes only a constant. -/
theorem translate (hx : P.geometric.IsCycle x) (hy : P.dual.IsCycle y) :
    ∃ L : E →L[ℝ] ℂ, ∀ u, (P.pairing.pair (x * (1, F.point u)) y : ℂ) =
      (P.pairing.pair x y : ℂ) * Complex.exp (L u) := by
  obtain ⟨L, hL⟩ := F.exists_form hy
  exact ⟨L, fun u => by
    rw [P.pairing.mul_left _ _ _ hx (F.cycle u) (geometric_mul hx (F.cycle u)) hy, hL,
      Units.val_mul]⟩

theorem smooth (hx : P.geometric.IsCycle x) (hy : P.dual.IsCycle y) :
    ContDiff ℝ ∞ (fun u => (P.pairing.pair (x * (1, F.point u)) y : ℂ)) := by
  obtain ⟨L, hL⟩ := F.translate hx hy
  simp_rw [hL]
  exact contDiff_const.mul L.contDiff.cexp

theorem smooth_inverse (hx : P.geometric.IsCycle x) (hy : P.dual.IsCycle y) :
    ContDiff ℝ ∞ (fun u => ((P.pairing.pair (x * (1, F.point u)) y)⁻¹ : ℂˣ).val) := by
  simp only [Units.val_inv_eq_inv_val]
  exact (F.smooth hx hy).inv (fun _ => Units.ne_zero _)

end PointFlow
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow

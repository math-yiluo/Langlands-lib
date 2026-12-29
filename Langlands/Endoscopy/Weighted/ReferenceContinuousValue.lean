import Langlands.Endoscopy.Weighted.ReferenceUnitNorm
import Langlands.Endoscopy.Weighted.ReferenceInertiaShift
import Langlands.Endoscopy.Weighted.ContinuousLogPlacement
import Langlands.Geometry.Building.Kottwitz.CompositumUniformizer

/-! # Vanishing of the continuous class at an integral reference pair -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair
open groupCohomology BrauerComparison TorusLogarithm IsWeilProjection
open scoped Classical
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W : Type} [Group W]
  [MulDistribMulAction W (SeparableClosure F)ˣ]
  {π : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection π)
  (ha : ∀ (w : W) (a : (SeparableClosure F)ˣ), Units.map (π w).toMonoidHom a = w • a)
  {ι : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  (P : WordPair W (SeparableClosure F)ˣ ι)
  (r : LocalLogs π P.X P.p P.x P.z)
local notation "Ω" => SeparableClosure F

/-- Period evaluations on the single Frobenius value and the geometric point. -/
structure IntegralAt (w : W) : Prop where
  left : ∀ b, P.E.left b (P.x.1 w) ∈ integralUnits F
  right : ∀ c, P.E.right c P.x.2 ∈ integralUnits F

include ha in
private theorem integral_action {a : Ωˣ} (h : a ∈ integralUnits F) (w : W) :
    w • a ∈ integralUnits F := by
  rw [← ha]
  change LocalGalois.Separable.sepClosureValuation F (π w a.val) = 1
  rw [Geometry.Building.Kottwitz.CompositumUniformizer.sepClosureValuation_map]
  exact h

include ha in
theorem integral_cup (t : TorusLogarithm P.p P.z) (g w : W) (h : P.IntegralAt w) :
    (P.E.boundary t P.hz).cup P.x (g,w) ∈ integralUnits F := by
  change P.E.left (t.b P.hz g) (P.X.act₀ g (P.x.1 w)) *
    P.E.right (t.c P.hz g w) (P.X.act₁ (g * w) P.x.2) ∈ integralUnits F
  refine (integralUnits F).mul_mem ?_ ?_
  · let a := t.b P.hz g
    have he : act₁ P.p g (act₁ P.p g⁻¹ a) = a := by
      apply Subtype.ext
      change P.L.act₁ g (P.L.act₁ g⁻¹ a.val) = a.val
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
    have he' := P.E.eq_left g (act₁ P.p g⁻¹ a) (P.x.1 w)
    rw [he] at he'
    exact he'.symm ▸ integral_action ha (h.left _) g
  · let a := t.c P.hz g w
    have he : act₀ P.p (g * w) (act₀ P.p (g * w)⁻¹ a) = a := by
      apply Subtype.ext
      change P.L.act₀ (g * w) (P.L.act₀ (g * w)⁻¹ a.val) = a.val
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
    have he' := P.E.eq_right (g * w) (act₀ P.p (g * w)⁻¹ a) P.x.2
    rw [he] at he'
    exact he'.symm ▸ integral_action ha (h.right _) (g * w)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include r in
theorem extends_normalized : ExtendsLocally π P.normalizedLog.l :=
  r.second.comp (fun y => if y = 1 then 1 else (P.h₀ y).choose)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include r in
theorem extends_cup : ExtendsLocally (Prod.map π π)
    ((P.E.boundary P.normalizedLog P.hz).cup P.x) := by
  let t := P.normalizedLog
  let q := Prod.map π π
  have a := r.pull (q := q) Prod.fst Prod.fst continuous_fst (fun _ => rfl)
  have b := r.pull (q := q) Prod.snd Prod.snd continuous_snd (fun _ => rfl)
  have ab := a.mul b P.hx P.hz
  have hl := P.extends_normalized r
  have h₁ := hl.pull (q := q) Prod.fst Prod.fst continuous_fst (fun _ => rfl)
  have h₂ := hl.pull (q := q) Prod.snd Prod.snd continuous_snd (fun _ => rfl)
  have hm := hl.pull (q := q) (fun w => w.1 * w.2) (fun γ => γ.1 * γ.2)
    (by fun_prop) (fun _ => map_mul π _ _)
  have hb : ExtendsLocally q (fun w => t.b P.hz w.1) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact (a.log₁ t.s).comp₂ h₁ (fun u v => u / t.s / P.L.d v)
  have hc : ExtendsLocally q (fun w => t.c P.hz w.1 w.2) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact (h₁.comp₂ (h₂.diagonal a.log₀) (· * ·)).comp₂ hm (· / ·)
  exact (hb.comp₂ (b.first.diagonal a.geo₀) (fun k u => P.E.left k u)).comp₂
    (hc.comp₂ (ab.geo₁ P.x.2) (fun k v => P.E.right k v)) (· * ·)

/-- The reference class before application of a local invariant. -/
def continuousValue (d : IsWeilProjection π)
    (ha : ∀ (w : W) (a : Ωˣ), Units.map (π w).toMonoidHom a = w • a)
    (r : LocalLogs π P.X P.p P.x P.z) : continuousUnitCohomology F Ω 2 :=
  r.value P.hx P.hz P.E P.h₀ P.h₁ d.dense ha

theorem continuous_zero (u : P.Unramified) (he : u.degree = d.degree)
    (hu : P.IntegralAt d.φ) : P.continuousValue d ha r = 0 := by
  let C := P.E.boundary P.normalizedLog P.hz
  have hs := P.extends_cup r
  have h := LocalLogs.of_log d.dense ha r P.hx P.hz P.E P.h₀ P.h₁ P.normalizedLog
    (P.extends_normalized r) hs (C.cup_cycle P.hx) rfl
  apply h.symm.trans
  exact d.unitClass_zero ha (C.cup_cycle P.hx) hs
    (fun _ hi => u.left (by rwa [he])) (fun _ hi => u.right (by rwa [he]))
    (fun i => P.integral_cup ha P.normalizedLog (d.φ ^ i) d.φ hu)

theorem continuous_shift_zero (a : P.U) (h : P.X.regular (P.x * P.X.boundary a).1)
    (u : (P.translate a h).Unramified) (he : u.degree = d.degree)
    (hu : (P.translate a h).IntegralAt d.φ) : P.continuousValue d ha r = 0 := by
  have r' : LocalLogs π P.X P.p (P.x * P.X.boundary a) P.z :=
    { r with first := r.first.comp₂ (r.geo₀ a) (fun v w => v * (a⁻¹ * w)) }
  exact (LocalLogs.geometric_boundary d.dense ha r P.hx P.hz P.E P.h₀ P.h₁ a
    (P.translate a h).hx r').symm.trans ((P.translate a h).continuous_zero d ha r' u he hu)

end Langlands.Endoscopy.Weighted.WeylCup.WordPair

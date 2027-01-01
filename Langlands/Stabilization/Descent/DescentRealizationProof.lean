import Langlands.Stabilization.Descent.DescentRealization

/-! # Realizing a cohomology lift with the original torus cochain -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Global GeometricCoefficients

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L)

/-- Multiply by the inverse coboundary of a lift of the correcting element. -/
private theorem exact_lift {t : W → R.T} (ht : R.HasLift t) :
    ∃ u : W → R.T, Continuous (R.j ∘ u) ∧ (∀ w v, u (w * v) = u w * R.σ w (u v)) ∧
      ∀ w, R.q (u w) = R.q (t w) := by
  obtain ⟨u, b, hu, hcross, hq⟩ := ht
  obtain ⟨x, rfl⟩ := R.ontoQ b
  refine ⟨fun w => u w * x * (R.σ w x)⁻¹, ?_, ?_, ?_⟩
  · simp only [Function.comp_def, map_mul, map_inv, R.action]
    exact (hu.mul continuous_const).mul
      ((R.r.continuous.mul continuous_const).mul R.r.continuous.inv).inv
  · intro w v
    dsimp only
    rw [hcross, map_mul R.σ, MulAut.mul_apply, map_mul (R.σ w), map_mul (R.σ w), map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · intro w
    rw [map_mul, map_mul, hq, map_inv, R.actQ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

private theorem torus_le : R.j.range ≤ L.dual := by
  rintro _ ⟨x, rfl⟩
  exact R.dual x

private theorem centralizes (s : R.T) : ∀ y ∈ R.j.range, R.j s * y = y * R.j s := by
  rintro _ ⟨x, rfl⟩
  rw [← map_mul, mul_comm, map_mul]

private def lift (s : R.T) (u : W → R.T) (hu : Continuous (R.j ∘ u))
    (hcross : ∀ w v, u (w * v) = u w * R.σ w (u v)) : DescentLift L where
  T := R.j.range
  le := R.torus_le
  abelian := by rintro _ ⟨x, rfl⟩; exact R.centralizes x
  stable := by rintro _ ⟨x, rfl⟩; exact ⟨_, R.twist x⟩
  r := R.r
  lifts := R.above
  normalizes := by rintro w _ ⟨x, rfl⟩; exact ⟨_, R.action w x⟩
  fixed := R.fixed
  s := R.j s
  s_mem := ⟨_, rfl⟩
  t := R.j ∘ u
  continuous := hu
  t_mem w := ⟨_, rfl⟩
  crossed w v := by simp only [Function.comp_apply, hcross, map_mul, R.action]

/-- The ratio of the two lifts is fixed by the twist, so it cancels from (2). -/
private theorem lift_defect {t u : W → R.T} (s : R.T) (hu : Continuous (R.j ∘ u))
    (hcross : ∀ w v, u (w * v) = u w * R.σ w (u v)) (hq : ∀ w, R.q (u w) = R.q (t w)) :
    (R.lift s u hu hcross).defect = R.obstruction t s := by
  funext w
  have hm := (R.kerQ (u w * (t w)⁻¹)).mp (by rw [map_mul, map_inv, hq, mul_inv_cancel])
  have hc := (connectedComponentIn_subset _ _ hm).2
  have he : R.θ (u w * (t w)⁻¹) = u w * (t w)⁻¹ := by
    apply R.faithful
    rw [R.twist, hc, mul_inv_cancel_right]
  rw [map_mul, map_inv] at he
  have hdiff : u w * (R.θ (u w))⁻¹ = t w * (R.θ (t w))⁻¹ := by
    rw [show R.θ (u w) = u w * (t w)⁻¹ * R.θ (t w) from
      (mul_inv_eq_iff_eq_mul.mp he)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  unfold obstruction
  rw [← hdiff, map_mul, map_mul, map_mul, map_inv, map_inv, R.twist, R.action]
  rfl

private theorem central {t : W → R.T} {s : R.T} (h : R.C.IsCycle (R.q ∘ t, R.p s))
    (w : W) : R.obstruction t s w ∈ center L.toMatrixLGroup := by
  have he : R.C.d (R.q (t w)) = (R.p s)⁻¹ * R.C.act₁ w (R.p s) := h.2.2 w
  rw [obstruction, ← R.kerP, map_mul, map_inv, mul_inv_eq_one, map_mul, ← R.differential,
    he, R.actP, mul_comm _ (R.p s), mul_inv_cancel_left]

/-- The prescribed cochain and the corrected lift give elements of the same fibre
because the connected fixed torus lies in the neutral centralizer. -/
private theorem return_lift {b : W → ComplexGL L.n} (D : EndoscopicDatum L b)
    {t u : W → R.T} {s : R.T} (hs : D.s = R.j s * L.twist)
    (hq : ∀ w, R.q (u w) = R.q (t w)) (c : W →ₜ* ComplexGL L.n)
    (hc : ∀ w, c w = (R.j (u w))⁻¹ * R.r w)
    (hf : ∀ x w, (x, w) ∈ D.group ↔ x * (c w)⁻¹ ∈ D.dual) (w : W) :
    ((R.j (t w))⁻¹ * R.r w, w) ∈ D.group := by
  rw [hf, hc, show (R.j (t w))⁻¹ * R.r w * ((R.j (u w))⁻¹ * R.r w)⁻¹ =
    R.j ((t w)⁻¹ * u w) by rw [map_mul, map_inv]; group]
  have hm := (R.kerQ ((t w)⁻¹ * u w)).mp (by rw [map_mul, map_inv, hq, inv_mul_cancel])
  change _ ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
  rw [D.dual_eq, hs]
  refine connectedComponentIn_mono 1 ?_ hm
  rintro y ⟨hy, he⟩
  exact ⟨R.torus_le hy, by rw [mul_assoc, he, ← mul_assoc, R.centralizes s y hy, mul_assoc]⟩

private theorem intersection {b : W → ComplexGL L.n} (D : EndoscopicDatum L b)
    {s : R.T} (hs : D.s = R.j s * L.twist) (hm : R.MaximalFixed s)
    (x : R.T) (hx : R.j x ∈ D.dual) : R.q x = 1 := by
  change R.j x ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group} at hx
  rw [D.dual_eq, hs] at hx
  refine (R.kerQ x).mpr (hm (R.j x) hx ?_)
  exact fun y hy => R.centralizes x y (connectedComponentIn_subset _ _ hy).1

end DescentChart

set_option maxHeartbeats 800000 in
/-- Realize the projected cycle with its prescribed cochain and characterize
the resulting torus equivalence class in the same chart. -/
theorem descentRealization : DescentRealizationStatement := by
  intro hsec hinertia hchart F _ _ X V R t s hcycle hlift hclosed hss hmax hlocal A C _ _ _ P hi
  obtain ⟨u, hu, hcross, hq⟩ := R.exact_lift hlift
  let M := R.lift s u hu hcross
  have he : M.defect = R.obstruction t s := R.lift_defect s hu hcross hq
  have hb : ∀ w, M.defect w ∈ center X.base.L := by
    rw [he]
    exact R.central hcycle
  obtain ⟨hobs, _, hbuild⟩ := hsec M hb
  rw [he] at hobs
  refine ⟨hobs, ?_⟩
  obtain ⟨G, hG, hs, c, hc, hf⟩ := hbuild hclosed hss X.base.localization X.a X.cocycle
    (by rw [he]; exact hlocal)
  have hs' : G.datum.s = R.j s * X.L.twist := hs
  have ht := R.return_lift G.datum hs' hq c hc hf
  let d : R.Presentation G := ⟨s, t, hs', ht, (R.continuous _).mp hcycle.1,
    R.intersection G.datum hs' hmax⟩
  refine ⟨G, d, rfl, rfl, hG.trans he, ?_, fun E e => ((hchart R G d).2 E e).2⟩
  exact hinertia X V G R.j.range (R.j s) (R.j ∘ t) R.r R.torus_le (R.centralizes s) hs' ht P hi

end Langlands.Stabilization.Descent

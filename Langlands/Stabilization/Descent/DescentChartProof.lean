import Langlands.Stabilization.Descent.DescentChart

/-! # The descent cocycle and comparison by torus conjugators -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Principal
open scoped Pointwise

universe u v i

namespace DescentChart.Presentation

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {ι : Type i} {Wv : ι → Type v} [∀ k, Group (Wv k)] [∀ k, TopologicalSpace (Wv k)]
  {a : W → ComplexGL L.n} {f : ∀ k, Wv k →ₜ* W}
  {R : DescentChart L} {D E : GlobalEndoscopicDatum L a f}
  (d : R.Presentation D) (e : R.Presentation E)

private theorem commute (x y : R.T) : R.j x * R.j y = R.j y * R.j x := by
  rw [← map_mul, mul_comm, map_mul]

/-- The fibre over `w` is the right translate of the endoscopic dual by any lift of `w`. -/
private theorem fibre {b : W → ComplexGL L.n} (G : EndoscopicDatum L b)
    {w : W} {y : ComplexGL L.n} (hy : (y, w) ∈ G.group) (z : ComplexGL L.n) :
    (z, w) ∈ G.group ↔ z * y⁻¹ ∈ G.dual := by
  have he : (z, w) * (y, w)⁻¹ = (z * y⁻¹, (1 : W)) := by simp [Prod.mul_def]
  change _ ↔ (z * y⁻¹, (1 : W)) ∈ G.group
  rw [← he, G.group.mul_mem_cancel_right (G.group.inv_mem hy)]

include d in
private theorem kernel_iff (x : R.T) : R.j x ∈ D.datum.dual ↔ R.q x = 1 := by
  refine ⟨d.intersection x, fun h => ?_⟩
  change R.j x ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.datum.group}
  rw [D.datum.dual_eq, d.twisted]
  refine connectedComponentIn_mono 1 ?_ ((R.kerQ x).mp h)
  rintro y ⟨⟨z, rfl⟩, hy⟩
  exact ⟨R.dual z, by rw [mul_assoc, hy, ← mul_assoc, commute d.s z, mul_assoc]⟩

private theorem lift_iff (w : W) (y : R.T) :
    ((R.j y)⁻¹ * R.r w, w) ∈ D.datum.group ↔ R.q (d.t w) = R.q y := by
  have he : (R.j y)⁻¹ * R.r w * ((R.j (d.t w))⁻¹ * R.r w)⁻¹ = R.j (y⁻¹ * d.t w) := by
    rw [map_mul, map_inv]
    group
  rw [fibre D.datum (d.lifts w), he, d.kernel_iff, map_mul, map_inv, inv_mul_eq_one, eq_comm]

private theorem crossed (w v : W) :
    R.q (d.t (w * v)) = R.q (d.t w) * R.C.act₀ w (R.q (d.t v)) := by
  rw [← R.actQ, ← map_mul, ← d.lift_iff]
  have h := D.datum.group.mul_mem (d.lifts w) (d.lifts v)
  rw [Prod.mul_def] at h
  rw [mul_comm (d.t w), map_mul R.j, R.action, map_mul R.r]
  convert h using 2
  group

/-- Before passing to the adjoint quotient, the defect in the differential equation
is exactly the datum's conjugation cocycle (MW VII.6.4, pp. 840–841). -/
private theorem obstruction (w : W) :
    R.j (d.t w * (R.θ (d.t w))⁻¹ * d.s * (R.σ w d.s)⁻¹) = D.datum.cocycle w := by
  have h := congrArg Prod.fst (D.datum.conj _ (d.lifts w))
  change D.datum.s * ((R.j (d.t w))⁻¹ * R.r w) * D.datum.s⁻¹ =
    D.datum.cocycle w * ((R.j (d.t w))⁻¹ * R.r w) at h
  rw [d.twisted] at h
  have hc := Subgroup.mem_centralizer_iff.mp (D.datum.isCocycle.2.1 w).2 _ (R.dual (d.t w))
  have hs := (show Commute (R.j d.s) (R.j (R.θ (d.t w))) from commute _ _).inv_right.eq
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, R.action]
  calc
    _ = R.j (d.t w) * (R.j d.s * (R.j (R.θ (d.t w)))⁻¹) * R.r w * (R.j d.s)⁻¹ *
        (R.r w)⁻¹ := by rw [hs]; group
    _ = R.j (d.t w) * (R.j d.s * L.twist * ((R.j (d.t w))⁻¹ * R.r w) *
        (R.j d.s * L.twist)⁻¹) * (R.r w)⁻¹ := by
      have he : L.twist⁻¹ * R.r w = R.r w * L.twist⁻¹ :=
        (show Commute L.twist (R.r w) from R.fixed w).inv_left.eq
      rw [R.twist, mul_inv_rev, mul_inv_rev, inv_inv]
      simp only [mul_assoc]
      rw [← mul_assoc L.twist⁻¹ (R.r w), he]
      group
    _ = _ := by rw [h, ← mul_assoc, hc]; group

private theorem cycle : R.C.IsCycle d.pair := by
  refine ⟨(R.continuous _).mpr d.regular, d.crossed, fun w => ?_⟩
  have h := D.datum.isCocycle.2.1 w
  rw [← d.obstruction w, ← R.kerP, map_mul, map_inv, mul_inv_eq_one, map_mul, R.actP] at h
  change R.C.d (R.q (d.t w)) = (R.p d.s)⁻¹ * R.C.act₁ w (R.p d.s)
  rw [R.differential, ← h, mul_comm _ (R.p d.s), inv_mul_cancel_left]

private theorem conjugate_kernel {x z : ComplexGL L.n} (hx : x ∈ L.dual)
    (hz : z ∈ center L.toMatrixLGroup) (he : x * D.datum.s * x⁻¹ = z * E.datum.s)
    {y : ComplexGL L.n} (hy : y ∈ D.datum.dual) : x * y * x⁻¹ ∈ E.datum.dual := by
  let k := fun a => x * a * x⁻¹
  have hk : Continuous k := (continuous_const.mul continuous_id).mul continuous_const
  let U := {g | g ∈ L.dual ∧ D.datum.s * g = g * D.datum.s}
  have hi : k '' U ⊆ {g | g ∈ L.dual ∧ E.datum.s * g = g * E.datum.s} := by
    rintro _ ⟨g, ⟨hg, hs⟩, rfl⟩
    have hm : k g ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem hx hg) (L.dual.inv_mem hx)
    have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hm
    refine ⟨hm, mul_left_cancel (a := z) ?_⟩
    calc
      _ = x * (D.datum.s * g) * x⁻¹ := by rw [← mul_assoc, ← he]; unfold k; group
      _ = k g * (z * E.datum.s) := by rw [hs, ← he]; unfold k; group
      _ = _ := by rw [← mul_assoc, hc, mul_assoc]
  change y ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.datum.group} at hy
  change k y ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ E.datum.group}
  rw [D.datum.dual_eq] at hy
  rw [E.datum.dual_eq]
  have h := hk.continuousOn.image_connectedComponentIn_subset
    (show (1 : ComplexGL L.n) ∈ U from ⟨L.dual.one_mem, by simp⟩) (Set.mem_image_of_mem k hy)
  rw [show k 1 = 1 by simp [k]] at h
  exact connectedComponentIn_mono _ hi h

/-- Once `x` matches the twisted elements up to the centre, checking one lift
per fibre suffices. The family `c` need not be multiplicative. -/
private theorem groups_iff {x z : ComplexGL L.n} (hx : x ∈ L.dual)
    (hz : z ∈ center L.toMatrixLGroup) (he : x * D.datum.s * x⁻¹ = z * E.datum.s)
    (c : W → ComplexGL L.n) (hc : ∀ w, (c w, w) ∈ D.datum.group) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.datum.group = E.datum.group ↔
      ∀ w, (x * c w * x⁻¹, w) ∈ E.datum.group := by
  have mem (y : ComplexGL L.n) (w : W) :
      (y, w) ∈ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.datum.group ↔
      (x⁻¹ * y * x, w) ∈ D.datum.group := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
      ConjAct.toConjAct_smul]
    simp only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv,
      inv_one, one_mul, mul_one]
  constructor
  · intro h w
    rw [← h, mem, show x⁻¹ * (x * c w * x⁻¹) * x = c w by group]
    exact hc w
  intro h
  have hrev : x⁻¹ * E.datum.s * x⁻¹⁻¹ = z⁻¹ * D.datum.s := by
    have hz' := Subgroup.mem_centralizer_iff.mp hz.2 _ (L.dual.inv_mem hx)
    apply mul_left_cancel (a := z)
    calc
      _ = x⁻¹ * (z * E.datum.s) * x := by rw [inv_inv, ← mul_assoc, ← mul_assoc, ← hz']; group
      _ = _ := by rw [← he]; group
  ext ⟨y, w⟩
  rw [mem, fibre D.datum (hc w), fibre E.datum (h w)]
  constructor
  · intro hy
    convert conjugate_kernel hx hz he hy using 1
    group
  · intro hy
    convert conjugate_kernel (L.dual.inv_mem hx)
      ((center L.toMatrixLGroup).inv_mem hz) hrev hy using 1
    group

private theorem central_iff (x : R.T) :
    (∃ z ∈ center L.toMatrixLGroup, R.j x * D.datum.s * (R.j x)⁻¹ = z * E.datum.s) ↔
      R.p e.s = R.p d.s * R.C.d (R.q x) := by
  have he : R.j x * D.datum.s * (R.j x)⁻¹ * E.datum.s⁻¹ =
      R.j (d.s * (x * (R.θ x)⁻¹) * e.s⁻¹) := by
    rw [d.twisted, e.twisted, ← mul_assoc (R.j x), commute x d.s, map_mul, map_mul,
      map_mul, map_inv, map_inv, R.twist]
    group
  rw [R.differential, ← map_mul R.p, eq_comm, ← mul_inv_eq_one, ← map_inv R.p,
    ← map_mul R.p, R.kerP, ← he]
  constructor
  · rintro ⟨z, hz, h⟩
    rwa [h, mul_inv_cancel_right]
  · intro h
    exact ⟨_, h, by group⟩

private theorem compare (x : R.T) :
    D.IsEquivalence E (R.j x) ↔ e.pair = d.pair * R.C.boundary (R.q x) := by
  have ha (w : W) :
      (R.j x * ((R.j (d.t w))⁻¹ * R.r w) * (R.j x)⁻¹, w) ∈ E.datum.group ↔
      R.q (e.t w) = R.q (d.t w) * ((R.q x)⁻¹ * R.C.act₀ w (R.q x)) := by
    rw [← R.actQ, ← map_inv R.q, ← map_mul R.q, ← map_mul R.q, ← e.lift_iff]
    have he : R.j x * ((R.j (d.t w))⁻¹ * R.r w) * (R.j x)⁻¹ =
        (R.j (d.t w * (x⁻¹ * R.σ w x)))⁻¹ * R.r w := by
      rw [show d.t w * (x⁻¹ * R.σ w x) = R.σ w x * (d.t w * x⁻¹) by ac_rfl,
        map_mul, map_mul, map_inv, R.action]
      group
    rw [he]
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨hx, hg, z, hz, he⟩
    have hm := (groups_iff hx hz he _ d.lifts).mp hg
    exact ⟨funext fun w => (ha w).mp (hm w), (d.central_iff e x).mp ⟨z, hz, he⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨z, hz, he⟩ := (d.central_iff e x).mpr h₂
    exact ⟨R.dual x, (groups_iff (R.dual x) hz he _ d.lifts).mpr
      (fun w => (ha w).mpr (congrFun h₁ w)), z, hz, he⟩

end DescentChart.Presentation

/-- The descent pair is a cycle, and the boundary of `q x` describes exactly
the equivalences implemented by `j x` in a common descent chart. -/
theorem descentChart : DescentChartStatement.{u, v, i} := by
  intro W _ _ L ι Wv _ _ a f R D d
  refine ⟨d.cycle, fun E e => ⟨d.compare e, ?_⟩⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨R.q x, (d.compare e x).mp hx⟩
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := R.ontoQ b
    exact ⟨x, (d.compare e x).mpr hb⟩

end Langlands.Stabilization.Descent

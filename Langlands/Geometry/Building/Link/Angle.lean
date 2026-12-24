import Langlands.Geometry.Building.Link.Star
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # The angular metric on the link -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open Real Set
open scoped RealInnerProductSpace

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}

theorem sphere_cos (u v : Sphere V) : cos (InnerProductGeometry.angle u.val v.val) =
    ⟪u.val, v.val⟫ := by rw [InnerProductGeometry.cos_angle, u.property, v.property, one_mul, div_one]

theorem sphere_dist_sq (u v : Sphere V) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (s • u.val) (t • v.val) ^ 2 = s^2 + t^2 - 2*s*t*⟪u.val, v.val⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs,
    Real.norm_of_nonneg ht, u.property, v.property, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem uniform_of_dist {Y : Type*} [MetricSpace Y] (f : X → Y)
    (g : ℝ → ℝ) (hg : Continuous g) (hz : g 0 = 0)
    (h : ∀ p q, dist (f p) (f q) = g (dist p q)) : UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hd'⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
  refine ⟨δ, hd, fun p q hpq => ?_⟩
  have hh := hd' (x := dist p q) (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hpq)
  rw [hz, ← h, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hh
  exact hh

namespace Atlas

variable [FiniteDimensional ℝ V] (E : Atlas V A X ι)

/-- Euclidean comparison angle at a sufficiently small common radius. -/
def angle (p q : Direction x) : ℝ :=
  let r := (E.exists_small x).choose
  arccos ((r^2 + r^2 - dist (E.step p r) (E.step q r)^2) / (2*r*r))

variable {E} {r s t : ℝ}

theorem Based.angle_dir (c : E.Based x) (u v : Sphere V) :
    E.angle (c.dir u) (c.dir v) = InnerProductGeometry.angle u.val v.val := by
  let r := (E.exists_small x).choose
  have hr : E.Small x r := (E.exists_small x).choose_spec
  refine arccos_eq_of_eq_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _) ?_
  rw [hr.step_dir, hr.step_dir, c.dist_point, sphere_dist_sq u v hr.pos.le hr.pos.le,
    sphere_cos, div_eq_iff (by have := hr.pos; positivity : 2*r*r ≠ 0)]
  ring

theorem Based.cos_dir (c : E.Based x) (u v : Sphere V) :
    cos (E.angle (c.dir u) (c.dir v)) = ⟪u.val, v.val⟫ := by rw [c.angle_dir, sphere_cos]

theorem Small.cosine (hs : E.Small x s) (ht : E.Small x t) (p q : Direction x) :
    dist (E.step p s) (E.step q t)^2 = s^2 + t^2 - 2*s*t*cos (E.angle p q) := by
  obtain ⟨c, u, v, rfl, rfl⟩ := E.common_dir p q
  rw [hs.step_dir, ht.step_dir, c.dist_point, c.cos_dir, sphere_dist_sq u v hs.pos.le ht.pos.le]

theorem Small.comparison (hs : E.Small x s) (ht : E.Small x t) (p q : Direction x) :
    arccos ((s^2 + t^2 - dist (E.step p s) (E.step q t)^2) / (2*s*t)) = E.angle p q := by
  apply arccos_eq_of_eq_cos (y := E.angle p q) (arccos_nonneg _) (arccos_le_pi _)
  have := hs.pos
  have := ht.pos
  rw [hs.cosine ht, div_eq_iff (by positivity : 2*s*t ≠ 0)]
  ring

theorem Small.comparison_segment (hr : E.Small x r) (p q : Segment x)
    (hs : 0 < s) (hsr : s ≤ r) (hsp : s ≤ p.length)
    (ht : 0 < t) (htr : t ≤ r) (htq : t ≤ q.length) :
    arccos ((s^2 + t^2 - dist (p.path s) (q.path t)^2) / (2*s*t)) = E.angle p.germ q.germ := by
  rw [← (hr.mono hs hsr).step_segment p hsp, ← (hr.mono ht htr).step_segment q htq]
  exact (hr.mono hs hsr).comparison (hr.mono ht htr) _ _

variable (E)

theorem angle_nonneg (p q : Direction x) : 0 ≤ E.angle p q := arccos_nonneg _

theorem angle_le_pi (p q : Direction x) : E.angle p q ≤ π := arccos_le_pi _

theorem angle_comm (p q : Direction x) : E.angle p q = E.angle q p := by
  obtain ⟨c, u, v, rfl, rfl⟩ := E.common_dir p q
  rw [c.angle_dir, c.angle_dir, InnerProductGeometry.angle_comm]

@[simp] theorem angle_self (p : Direction x) : E.angle p p = 0 := by
  obtain ⟨c, u, rfl⟩ := E.covers p
  rw [c.angle_dir, InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (by rw [u.property]; norm_num))]

@[simp] theorem angle_zero_iff (p q : Direction x) : E.angle p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ E.angle_self p⟩
  obtain ⟨r, hr⟩ := E.exists_small x
  apply hr.injective
  apply dist_eq_zero.mp
  have he := hr.cosine hr p q
  rw [h, cos_zero] at he
  change dist (E.step p r) (E.step q r) = 0
  nlinarith

/-- The intermediate radius in a flattened comparison hinge. -/
private theorem hinge (a b k : ℝ) :
    (k * (sin a + sin b))^2 + (k * sin (a+b))^2 -
      2*(k * (sin a + sin b))*(k * sin (a+b))*cos a =
    (k * sin a)^2 * (2 - 2*cos (a+b)) := by
  rw [sin_add, cos_add]
  linear_combination (k * sin a)^2 * sin_sq_add_cos_sq b -
    k^2 * (sin b ^ 2 + 2 * sin a * sin b) * sin_sq_add_cos_sq a

private theorem hinge_dist {p q : Direction x} {a b k : ℝ} (ha : E.angle p q = a)
    (hk : 0 < k) (hsa : 0 < sin a)
    (hl : E.Small x (k * (sin a + sin b))) (hm : E.Small x (k * sin (a+b))) :
    dist (E.step p (k * (sin a + sin b))) (E.step q (k * sin (a+b))) =
      k * sin a * √(2 - 2*cos (a+b)) := by
  rw [← Real.sqrt_sq dist_nonneg, hl.cosine hm, ha, hinge, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_pos hk hsa).le]

/-- Flatten the two shorter sides, choosing the middle point on the straight chord. -/
theorem angle_triangle (p q z : Direction x) : E.angle p z ≤ E.angle p q + E.angle q z := by
  by_cases h : π ≤ E.angle p q + E.angle q z
  · exact (E.angle_le_pi _ _).trans h
  have hlt := not_le.mp h
  rcases (E.angle_nonneg p q).eq_or_lt with hp | hp
  · rw [(E.angle_zero_iff _ _).mp hp.symm, E.angle_self, zero_add]
  rcases (E.angle_nonneg q z).eq_or_lt with hz | hz
  · rw [(E.angle_zero_iff _ _).mp hz.symm, E.angle_self, add_zero]
  let a := E.angle p q
  let b := E.angle q z
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi hp (by unfold a; linarith)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hz (by unfold b; linarith)
  have hs : 0 < sin (a+b) := sin_pos_of_pos_of_lt_pi (add_pos hp hz) hlt
  obtain ⟨r, hr⟩ := E.exists_small x
  let k := r / 2
  have hk : 0 < k := half_pos hr.pos
  let l := k * (sin a + sin b)
  let m := k * sin (a+b)
  have hl : E.Small x l := hr.mono (mul_pos hk (add_pos hsa hsb)) (by
    unfold l
    exact (mul_le_mul_of_nonneg_left (add_le_add (sin_le_one a) (sin_le_one b)) hk.le).trans
      (by unfold k; linarith))
  have hm : E.Small x m := hr.mono (mul_pos hk hs) (by
    unfold m
    exact (mul_le_mul_of_nonneg_left (sin_le_one (a+b)) hk.le).trans
      (by unfold k; linarith [hr.pos]))
  have hd : dist (E.step p l) (E.step z l) ≤ l * √(2 - 2*cos (a+b)) := by
    apply (dist_triangle _ (E.step q m) _).trans
    have h1 := E.hinge_dist (p := p) (q := q) (b := b) rfl hk hsa hl hm
    have h2 := E.hinge_dist (p := z) (q := q) (a := b) (b := a) (E.angle_comm z q) hk hsb
      (by rw [add_comm (sin b)]; exact hl) (by rw [add_comm b]; exact hm)
    rw [add_comm (sin b), add_comm b a] at h2
    rw [dist_comm (E.step q m)]
    change dist (E.step p (k * (sin a + sin b))) (E.step q (k * sin (a+b))) +
      dist (E.step z (k * (sin a + sin b))) (E.step q (k * sin (a+b))) ≤ _
    rw [h1, h2, show l = k * (sin a + sin b) from rfl]
    exact le_of_eq (by ring)
  have hd2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [hl.cosine hl, mul_pow l (√(2 - 2*cos (a+b))), Real.sq_sqrt
    (by linarith [cos_le_one (a+b)] : 0 ≤ 2 - 2*cos (a+b))] at hd2
  by_contra! he
  have hc := cos_lt_cos_of_nonneg_of_le_pi (add_pos hp hz).le (E.angle_le_pi _ _) he
  have hf := mul_lt_mul_of_pos_left hc (sq_pos_of_pos hl.pos)
  change l ^ 2 * cos (E.angle p z) < l ^ 2 * cos (a+b) at hf
  linarith

/-- Metric structure on germs, with angular distance in radians. -/
abbrev angularMetric (x : X) : MetricSpace (Direction x) where
  dist := E.angle
  dist_self := E.angle_self
  dist_comm := E.angle_comm
  dist_triangle := E.angle_triangle
  eq_of_dist_eq_zero := (E.angle_zero_iff _ _).mp

variable {E}

/-- Radial evaluation and its inverse are uniformly continuous. -/
def Small.uniformSphere (hr : E.Small x r) :
    letI := E.angularMetric x
    Direction x ≃ᵤ Metric.sphere x r := by
  let := E.angularMetric x
  refine { hr.sphereEquiv with
    uniformContinuous_toFun := ?_
    uniformContinuous_invFun := ?_ }
  · refine uniform_of_dist _ (fun a => √(r^2 + r^2 - 2*r*r*cos a)) (by fun_prop)
      (by rw [cos_zero, show r^2 + r^2 - 2*r*r*1 = 0 by ring, Real.sqrt_zero]) ?_
    intro p q
    change dist (E.step p r) (E.step q r) = √(r^2 + r^2 - 2*r*r*cos (E.angle p q))
    rw [← hr.cosine hr, Real.sqrt_sq dist_nonneg]
  · have h := hr.pos
    refine uniform_of_dist _ (fun d => arccos ((r^2 + r^2 - d^2) / (2*r*r)))
      (by fun_prop) (by
        rw [show (r^2 + r^2 - 0^2) / (2*r*r) = 1 from
          (div_eq_iff (by positivity)).mpr (by ring), arccos_one]) ?_
    intro y z
    obtain ⟨p, rfl⟩ := hr.sphereEquiv.surjective y
    obtain ⟨q, rfl⟩ := hr.sphereEquiv.surjective z
    change E.angle (hr.sphereEquiv.symm (hr.sphereEquiv p)) (hr.sphereEquiv.symm
      (hr.sphereEquiv q)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (hr.comparison hr p q).symm

theorem complete [CompleteSpace X] (E : Atlas V A X ι) (x : X) :
    letI := E.angularMetric x
    CompleteSpace (Direction x) := by
  let := E.angularMetric x
  obtain ⟨r, hr⟩ := E.exists_small x
  exact hr.uniformSphere.completeSpace_iff.mpr
    (completeSpace_coe_iff_isComplete.mpr Metric.isClosed_sphere.isComplete)

end Atlas
end Langlands.Geometry.Building.Link

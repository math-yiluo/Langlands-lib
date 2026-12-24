import Langlands.Geometry.Building.Link.Angle

/-! # Comparison of short triangles in the angular metric -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open Real Set Langlands.Geometry.Metric.KP
open scoped RealInnerProductSpace

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}

/-- Coefficient at the start of a minor arc of length `d`, evaluated at distance `t`. -/
def leftWeight (d t : ℝ) := sin (d - t) / sin d

/-- Coefficient at the end of the arc. -/
def rightWeight (d t : ℝ) := sin t / sin d

variable {d : ℝ}

theorem weights_cos (hd : 0 < d) (hd' : d < π) (s t : ℝ) :
    leftWeight d s * cos t + rightWeight d s * cos (d-t) = cos (s-t) := by
  have h := (sin_pos_of_pos_of_lt_pi hd hd').ne'
  unfold leftWeight rightWeight
  rw [sin_sub, cos_sub, cos_sub]
  field_simp
  ring

theorem weights_nonneg (hd : 0 < d) (hd' : d < π) {t : ℝ} (ht : t ∈ Icc 0 d) :
    0 ≤ leftWeight d t ∧ 0 ≤ rightWeight d t := by
  have hs := (sin_pos_of_pos_of_lt_pi hd hd').le
  exact ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
    (by linarith [ht.1])) hs, div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1
    (ht.2.trans hd'.le)) hs⟩

namespace Atlas

variable {E : Atlas V A X ι} (c : E.Based x)

private theorem Based.npc (u v : V) :
    IsNPCMidpoint (c.point u) (c.point v) (c.point ((1/2 : ℝ) • (u+v))) := by
  obtain ⟨m, hm⟩ := E.npc (c.point u) (c.point v)
  have hv := isNPCMidpoint_smul_add u v
  have h := hm (c.point ((1/2 : ℝ) • (u+v)))
  rw [c.dist_point, c.dist_point, c.dist_point, hv.dist_left, hv.dist_right] at h
  have he : m = c.point ((1/2 : ℝ) • (u+v)) := dist_eq_zero.mp (by nlinarith)
  exact he ▸ hm

variable [FiniteDimensional ℝ V] {r s : ℝ}

private theorem Small.point_cosine (hr : E.Small x r) (c : E.Based x) (u : Sphere V)
    (hs : 0 ≤ s) (hsr : s ≤ r) (z : Direction x) :
    dist (c.point (s • u.val)) (E.step z r)^2 =
      s^2 + r^2 - 2*s*r*cos (E.angle (c.dir u) z) := by
  rcases hs.eq_or_lt with he | h
  · subst s
    rw [zero_smul, c.point_zero, dist_comm, hr.dist_step]
    ring
  rw [← (hr.mono h hsr).step_dir c u, (hr.mono h hsr).cosine hr]

/-- An ambient midpoint, at a suitable small scale, gives spherical comparison
for a unit vector that is a nonnegative linear combination of the endpoints. -/
theorem Based.cos_combination (u v m : Sphere V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : m.val = a • u.val + b • v.val) (z : Direction x) :
    a * cos (E.angle (c.dir u) z) + b * cos (E.angle (c.dir v) z) ≤
      cos (E.angle (c.dir m) z) := by
  obtain ⟨r, hr⟩ := E.exists_small x
  let k := r / (1 + 2*a + 2*b)
  have hk : 0 < k := div_pos hr.pos (by positivity)
  have hsum : k + 2*k*a + 2*k*b = r := by
    unfold k
    field_simp
  have hu : 0 ≤ 2*k*a := by positivity
  have hv : 0 ≤ 2*k*b := by positivity
  have hm : (1/2 : ℝ) • ((2*k*a) • u.val + (2*k*b) • v.val) = k • m.val := by
    rw [he]
    module
  have h := c.npc ((2*k*a) • u.val) ((2*k*b) • v.val) (E.step z r)
  rw [hm, hr.point_cosine c m hk.le (by linarith), hr.point_cosine c u hu (by linarith),
    hr.point_cosine c v hv (by linarith), c.dist_point] at h
  have hpar := parallelogram_law_with_norm ℝ ((2*k*a) • u.val) ((2*k*b) • v.val)
  have hnorm : ‖(2*k*a) • u.val + (2*k*b) • v.val‖ = 2*k := by
    have hh := congrArg (fun y : V => ‖y‖) hm
    simp only [norm_smul, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), m.property] at hh
    linarith
  rw [hnorm, norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv,
    u.property, v.property] at hpar
  rw [dist_eq_norm] at h
  apply le_of_mul_le_mul_left _ (show 0 < 4*k*r by have := hr.pos; positivity)
  linarith only [h, hpar]

variable {c} {u v : Sphere V}

private theorem inner_arc (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π)
    (t : ℝ) :
    let w := leftWeight d t • u.val + rightWeight d t • v.val
    ⟪u.val, w⟫ = cos t ∧ ⟪v.val, w⟫ = cos (d-t) := by
  have hcos := c.cos_dir u v
  rw [h] at hcos
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    u.property, v.property, one_pow, mul_one, real_inner_comm u.val v.val, ← hcos]
  constructor
  · simpa using weights_cos hd hd' t 0
  · simpa [show cos (t-d) = cos (d-t) by rw [← cos_neg (t-d), neg_sub]] using weights_cos hd hd' t d

private theorem unit_arc (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π)
    (t : ℝ) : ‖leftWeight d t • u.val + rightWeight d t • v.val‖ = 1 := by
  let w := leftWeight d t • u.val + rightWeight d t • v.val
  have he : ⟪w, w⟫ = 1 := by
    change ⟪leftWeight d t • u.val + rightWeight d t • v.val, w⟫ = 1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (inner_arc h hd hd' t).1, (inner_arc h hd hd' t).2, weights_cos hd hd', sub_self, cos_zero]
  rw [real_inner_self_eq_norm_sq] at he
  change ‖w‖ = 1
  nlinarith [norm_nonneg w]

/-- Minor great-circle interpolation inside a specified apartment. -/
def Based.arc (c : E.Based x) (u v : Sphere V) (h : E.angle (c.dir u) (c.dir v) = d)
    (hd : 0 < d) (hd' : d < π) (t : ℝ) : Direction x :=
  c.dir ⟨_, unit_arc h hd hd' t⟩

theorem Based.angle_arc (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π)
    {s t : ℝ} (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) :
    E.angle (c.arc u v h hd hd' s) (c.arc u v h hd hd' t) = |s-t| := by
  have he : cos (E.angle (c.arc u v h hd hd' s) (c.arc u v h hd hd' t)) = cos (s-t) := by
    unfold Based.arc
    rw [c.cos_dir]
    simp only [inner_add_left, real_inner_smul_left, (inner_arc h hd hd' t).1,
      (inner_arc h hd hd' t).2, weights_cos hd hd']
  rw [← arccos_cos (E.angle_nonneg _ _) (E.angle_le_pi _ _), he, ← cos_abs,
    arccos_cos (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])]

theorem Based.arc_zero (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π) :
    c.arc u v h hd hd' 0 = c.dir u := by
  unfold Based.arc
  congr 1
  apply Subtype.ext
  simp [leftWeight, rightWeight, (sin_pos_of_pos_of_lt_pi hd hd').ne']

theorem Based.arc_end (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π) :
    c.arc u v h hd hd' d = c.dir v := by
  unfold Based.arc
  congr 1
  apply Subtype.ext
  simp [leftWeight, rightWeight, (sin_pos_of_pos_of_lt_pi hd hd').ne']

theorem Based.arc_eq (h : E.angle (c.dir u) (c.dir v) = d) (hd : 0 < d) (hd' : d < π)
    {t : ℝ} (ht : t ∈ Icc 0 d) {m : Direction x} (hu : E.angle (c.dir u) m = t)
    (hv : E.angle (c.dir v) m = d-t) : c.arc u v h hd hd' t = m := by
  have hw := weights_nonneg hd hd' ht
  have hh := c.cos_combination u v ⟨_, unit_arc h hd hd' t⟩ hw.1 hw.2 rfl m
  rw [hu, hv, weights_cos hd hd', sub_self, cos_zero] at hh
  apply (E.angle_zero_iff _ _).mp
  rw [← arccos_cos (E.angle_nonneg _ _) (E.angle_le_pi _ _)]
  exact arccos_eq_zero.mpr hh

variable (E)

theorem short_geodesic (p q : Direction x) (hd' : E.angle p q < π) :
    ∃ f : ℝ → Direction x, f 0 = p ∧ f (E.angle p q) = q ∧
      ∀ s ∈ Icc 0 (E.angle p q), ∀ t ∈ Icc 0 (E.angle p q), E.angle (f s) (f t) = |s-t| := by
  rcases (E.angle_nonneg p q).eq_or_lt with hd | hd
  · obtain rfl := (E.angle_zero_iff _ _).mp hd.symm
    exact ⟨fun _ => p, rfl, rfl, by simp⟩
  obtain ⟨c, u, v, rfl, rfl⟩ := E.common_dir p q
  exact ⟨c.arc u v rfl hd hd', Based.arc_zero rfl hd hd', Based.arc_end rfl hd hd',
    fun _ hs _ ht => Based.angle_arc rfl hd hd' hs ht⟩

theorem compare_side (p q m z : Direction x) (hd : 0 < E.angle p q)
    (hd' : E.angle p q < π) (hm : E.angle p m + E.angle q m = E.angle p q) :
    leftWeight (E.angle p q) (E.angle p m) * cos (E.angle p z) +
      rightWeight (E.angle p q) (E.angle p m) * cos (E.angle q z) ≤ cos (E.angle m z) := by
  obtain ⟨c, u, v, rfl, rfl⟩ := E.common_dir p q
  have ht : E.angle (c.dir u) m ∈ Icc 0 (E.angle (c.dir u) (c.dir v)) :=
    ⟨E.angle_nonneg _ _, by linarith [E.angle_nonneg (c.dir v) m]⟩
  have hw := weights_nonneg hd hd' ht
  have he := Based.arc_eq (c := c) (u := u) (v := v) (m := m) rfl hd hd' ht rfl (by linarith)
  have hh := c.cos_combination u v ⟨_, unit_arc rfl hd hd' (E.angle (c.dir u) m)⟩ hw.1 hw.2 rfl z
  exact hh.trans_eq (congrArg (fun w => cos (E.angle w z)) he)

end Atlas

/-- Cosine of the comparison distance between two interpolated points on sides
of lengths `a` and `b` from a common vertex, with third side `c`. -/
def modelCos (a b c s t : ℝ) : ℝ :=
  leftWeight a s * cos t +
    rightWeight a s * (leftWeight b t * cos a + rightWeight b t * cos c)

theorem modelCos_inner (u v w : Sphere V) {a b c : ℝ}
    (hab : ⟪u.val, v.val⟫ = cos a) (hac : ⟪u.val, w.val⟫ = cos b)
    (hbc : ⟪v.val, w.val⟫ = cos c) (hb : 0 < b) (hb' : b < π) (s t : ℝ) :
    modelCos a b c s t =
      ⟪leftWeight a s • u.val + rightWeight a s • v.val,
        leftWeight b t • u.val + rightWeight b t • w.val⟫ := by
  have ht : leftWeight b t + rightWeight b t * cos b = cos t := by
    simpa using weights_cos hb hb' t 0
  simp only [modelCos, inner_add_left, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, u.property, one_pow, mul_one,
    real_inner_comm u.val v.val, hab, hac, hbc]
  rw [← ht]
  ring

/-- CAT(1) in the angular metric of diameter at most π. Distance comparison
is stated in cosines with exact spherical interpolation coefficients. -/
structure CATOne (Y : Type*) [MetricSpace Y] : Prop where
  complete : CompleteSpace Y
  bound : ∀ p q : Y, dist p q ≤ π
  geodesic : ∀ p q : Y, dist p q < π →
    ∃ f : ℝ → Y, f 0 = p ∧ f (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (f s) (f t) = |s-t|
  comparison : ∀ p q z m n : Y, dist p q + dist p z + dist q z < 2*π →
    0 < dist p q → 0 < dist p z →
    dist p m + dist q m = dist p q → dist p n + dist z n = dist p z →
    modelCos (dist p q) (dist p z) (dist q z) (dist p m) (dist p n) ≤ cos (dist m n)

namespace Atlas

variable [FiniteDimensional ℝ V] (E : Atlas V A X ι)

theorem compare_triangle (p q z m n : Direction x)
    (h : E.angle p q + E.angle p z + E.angle q z < 2*π)
    (ha : 0 < E.angle p q) (hb : 0 < E.angle p z)
    (hm : E.angle p m + E.angle q m = E.angle p q)
    (hn : E.angle p n + E.angle z n = E.angle p z) :
    modelCos (E.angle p q) (E.angle p z) (E.angle q z) (E.angle p m) (E.angle p n) ≤
      cos (E.angle m n) := by
  have ha' : E.angle p q < π := by
    linarith [E.angle_triangle p z q, E.angle_comm q z]
  have hb' : E.angle p z < π := by linarith [E.angle_triangle p q z]
  have hh := E.compare_side p z n q hb hb' hn
  rw [E.angle_comm z q, E.angle_comm n q] at hh
  apply le_trans _ (E.compare_side p q m n ha ha' hm)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh
    (weights_nonneg ha ha' ⟨E.angle_nonneg _ _, by linarith [E.angle_nonneg q m]⟩).2)

theorem catOne [CompleteSpace X] (x : X) :
    letI := E.angularMetric x
    CATOne (Direction x) := by
  let := E.angularMetric x
  exact ⟨E.complete x, E.angle_le_pi, E.short_geodesic, E.compare_triangle⟩

end Atlas
end Langlands.Geometry.Building.Link

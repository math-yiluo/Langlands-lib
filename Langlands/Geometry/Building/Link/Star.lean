import Langlands.Geometry.Building.Link.Germ

/-! # Uniform small spheres and simultaneous apartment representatives -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open AffineRootSystem Set

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}

/-- Sign specialization for the entire vector arrangement. -/
def Below (Φ : Set (Module.Dual ℝ V)) (u v : V) : Prop :=
  ∀ α ∈ Φ, SignType.sign (α u) = 0 ∨ SignType.sign (α u) = SignType.sign (α v)

theorem Below.refl (Φ : Set (Module.Dual ℝ V)) (u : V) : Below Φ u u := fun _ _ => .inr rfl

namespace Atlas

variable {E : Atlas V A X ι}

/-- One linear Weyl element works simultaneously on the entire centered overlap. -/
theorem Based.transition (c d : E.Based x) : ∃ w ∈ derivativeWeylGroup E.roots,
    ∀ v u, c.point v = d.point u → w v = u := by
  obtain ⟨e, he, h⟩ := E.change c.index d.index
  refine ⟨e.linear, he.2, fun v u hu => ?_⟩
  have h0 := h _ _ (c.at_base.trans d.at_base.symm)
  have hv := h (v +ᵥ c.base) (u +ᵥ d.base) hu
  rw [AffineEquiv.map_vadd, h0] at hv
  simpa using congrArg (fun p => p -ᵥ d.base) hv

theorem Based.transition_dir (c d : E.Based x) : ∃ w ∈ derivativeWeylGroup E.roots,
    ∀ u v : Sphere V, c.dir u = d.dir v → w u.val = v.val := by
  obtain ⟨w, hw, h⟩ := c.transition d
  refine ⟨w, hw, fun u v huv => ?_⟩
  obtain ⟨t, ht, hh⟩ := (c.dir_eq_iff d u v).mp huv
  have he := h _ _ (hh t ⟨ht.le, le_rfl⟩)
  rw [map_smul] at he
  exact smul_right_injective V ht.ne' he

/-- A positive radius for which the closed ball in each apartment is in the
open star of the facet at the base. -/
structure Small (E : Atlas V A X ι) (x : X) (r : ℝ) : Prop where
  pos : 0 < r
  star : ∀ (c : E.Based x) (a : A), dist a c.base ≤ r → c.base ∈ facetClosure E.roots a

variable {r : ℝ}

theorem exists_small [FiniteDimensional ℝ V] (E : Atlas V A X ι) (x : X) :
    ∃ r, E.Small x r := by
  obtain ⟨d, _⟩ := E.through x x
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_mem_facetClosure E.arrangement.finite_bounded_at d.base)
  refine ⟨δ / 2, half_pos hδ, fun c a ha => ?_⟩
  obtain ⟨e, he, heq⟩ := E.change c.index d.index
  have h0 := heq _ _ (c.at_base.trans d.at_base.symm)
  apply (mem_facetClosure_apply_iff he.1 _ _).mp
  rw [h0]
  apply h
  have hlin : e.linear (a -ᵥ c.base) = e a -ᵥ e c.base := e.toAffineMap.linear_apply_vsub _ _
  rw [← h0, dist_eq_norm_vsub V, ← hlin, E.invariant e.linear he.2,
    ← dist_eq_norm_vsub V]
  exact ha.trans_lt (half_lt_self hδ)

namespace Small

variable (hr : E.Small x r)
include hr

theorem mono {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : E.Small x s :=
  ⟨hs, fun c a ha => hr.star c a (ha.trans hsr)⟩

/-- Every apartment meeting the ball already contains its center. -/
theorem center {y : X} (hy : dist y x ≤ r) (i : ι) (hi : y ∈ range (E.chart i)) :
    x ∈ range (E.chart i) := by
  obtain ⟨c, hc⟩ := E.through x y
  rw [c.range_point] at hc
  obtain ⟨a, rfl⟩ := hc
  have hdist : dist a c.base ≤ r := by
    rw [← (E.isometry c.index).dist_eq, c.at_base]
    exact hy
  simpa only [c.at_base] using E.subcomplex c.index i a hi c.base (hr.star c a hdist)

theorem incident (c : E.Based x) (u : Sphere V) {t : ℝ} (ht : 0 < t) (htr : t ≤ r) :
    c.base ∈ facetClosure E.roots (t • u.val +ᵥ c.base) := by
  apply hr.star
  rw [← (E.isometry c.index).dist_eq, c.at_base]
  exact (c.radial u ht.le).le.trans htr

/-- For small positive steps, only roots vanishing at the base can change
sign. Weak specialization of the full fan therefore implies affine incidence. -/
theorem specialize (c : E.Based x) {u v : Sphere V}
    (huv : Below (derivativeRoots E.roots) u.val v.val)
    {s t : ℝ} (hs : 0 < s) (hsr : s ≤ r) (ht : 0 < t) (htr : t ≤ r) :
    s • u.val +ᵥ c.base ∈ facetClosure E.roots (t • v.val +ᵥ c.base) := by
  intro ψ hψ
  by_cases hz : ψ c.base = 0
  · rw [GalleryGeometry.apply_smul_vadd, GalleryGeometry.apply_smul_vadd, hz, zero_add,
      zero_add, sign_mul, sign_mul, sign_pos hs, sign_pos ht, one_mul, one_mul]
    exact huv ψ.linear ⟨ψ, hψ, rfl⟩
  have hn : SignType.sign (ψ c.base) ≠ 0 := mt sign_eq_zero_iff.mp hz
  exact .inr (((hr.incident c u hs hsr ψ hψ).resolve_left hn).symm.trans
    ((hr.incident c v ht htr ψ hψ).resolve_left hn))

theorem extend {c d : E.Based x} {u v : Sphere V} (h : c.dir u = d.dir v) :
    c.point (r • u.val) = d.point (r • v.val) := by
  obtain ⟨w, _, hw⟩ := c.transition d
  obtain ⟨t, ht, hh⟩ := (c.dir_eq_iff d u v).mp h
  let s := min t r
  have hs : 0 < s := lt_min ht hr.pos
  have he := hh s ⟨hs.le, min_le_left _ _⟩
  have hw' := hw _ _ he
  rw [map_smul] at hw'
  have hwuv := smul_right_injective V hs.ne' hw'
  have hi : c.point (s • u.val) ∈ range (E.chart d.index) := by
    rw [he, ← d.range_point]
    exact mem_range_self _
  have hh' : c.point (r • u.val) ∈ range d.point := by
    rw [d.range_point]
    exact E.subcomplex c.index d.index _ hi _ (hr.specialize c (u := u) (v := u)
      (.refl _ _) hr.pos le_rfl hs (min_le_right _ _))
  obtain ⟨z, hz⟩ := hh'
  have hwz := hw _ _ hz.symm
  rw [map_smul, hwuv] at hwz
  exact hz.symm.trans (congrArg d.point hwz.symm)

end Small

/-- Equality at a single positive time implies equality of germs, even outside the star. -/
theorem Based.dir_eq_of_point {c d : E.Based x} {u v : Sphere V} (hr : 0 < r)
    (h : c.point (r • u.val) = d.point (r • v.val)) : c.dir u = d.dir v := by
  refine (c.dir_eq_iff d u v).2 ⟨r, hr, fun t ht => ?_⟩
  apply Langlands.Geometry.Metric.KP.eq_of_dist_eq_of_dist_add_eq E.npc
    (x := x) (y := c.point (r • u.val))
  · rw [dist_comm, c.radial u ht.1, dist_comm, d.radial v ht.1]
  · rw [c.speed, h, d.speed]
  · rw [dist_comm, c.radial u ht.1, c.speed, dist_comm, c.radial u hr.le,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring

variable (E)

/-- Evaluation in a chosen apartment representative. At small radii it is canonical. -/
def step (p : Direction x) (r : ℝ) : X :=
  (E.covers p).choose.point (r • (E.covers p).choose_spec.choose.val)

@[simp] theorem step_zero (p : Direction x) : E.step p 0 = x := by simp [step]

variable {E}

theorem Small.step_dir (hr : E.Small x r) (c : E.Based x) (u : Sphere V) :
    E.step (c.dir u) r = c.point (r • u.val) :=
  hr.extend (E.covers (c.dir u)).choose_spec.choose_spec

theorem Small.dist_step (hr : E.Small x r) (p : Direction x) : dist (E.step p r) x = r := by
  obtain ⟨c, u, rfl⟩ := E.covers p
  rw [hr.step_dir, c.radial _ hr.pos.le]

theorem Small.injective (hr : E.Small x r) : Function.Injective (fun p : Direction x => E.step p r) := by
  intro p q h
  obtain ⟨c, u, rfl⟩ := E.covers p
  obtain ⟨d, v, rfl⟩ := E.covers q
  exact Based.dir_eq_of_point hr.pos ((hr.step_dir c u).symm.trans (h.trans (hr.step_dir d v)))

theorem Small.mem_iff (hr : E.Small x r) (c : E.Based x) (p : Direction x) :
    E.step p r ∈ range c.point ↔ p ∈ range c.dir := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := c.polar hr.pos (hr.dist_step p) h
    exact ⟨u, hr.injective ((hr.step_dir c u).trans hu)⟩
  · rintro ⟨u, rfl⟩
    rw [hr.step_dir]
    exact mem_range_self _

theorem Small.step_segment (hr : E.Small x r) (p : Segment x) (hle : r ≤ p.length) :
    E.step p.germ r = p.path r := by
  obtain ⟨c, h⟩ := E.through x (p.path p.length)
  obtain ⟨u, hu⟩ := c.realize p h
  have hdir : p.germ = c.dir u :=
    (p.germ_eq_iff (c.raySegment u)).2 ⟨p.length, p.pos, fun _ ht => hu _ ht⟩
  rw [hdir, hr.step_dir, hu r ⟨hr.pos.le, hle⟩]

/-- The intersection of spherical apartments contains the closed face carried by
any common direction, including faces cut out by nonincident root directions. -/
theorem Based.mem_of_below [FiniteDimensional ℝ V] (c d : E.Based x) {u v : Sphere V}
    (h : c.dir v ∈ range d.dir) (huv : Below (derivativeRoots E.roots) u.val v.val) :
    c.dir u ∈ range d.dir := by
  obtain ⟨r, hr⟩ := E.exists_small x
  rw [← hr.mem_iff, hr.step_dir, d.range_point] at h ⊢
  exact E.subcomplex c.index d.index _ h _
    (hr.specialize c huv hr.pos le_rfl hr.pos le_rfl)

/-- All positive small radii identify the link bijectively with the actual sphere. -/
def Small.sphereEquiv (hr : E.Small x r) : Direction x ≃ Metric.sphere x r :=
  Equiv.ofBijective (fun p => ⟨E.step p r, hr.dist_step p⟩) (by
    refine ⟨fun _ _ h => hr.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := E.through x y
    obtain ⟨u, hu⟩ := c.polar hr.pos hy hc
    exact ⟨c.dir u, Subtype.ext ((hr.step_dir c u).trans hu)⟩)

/-- Simultaneous apartment realization of any two directions. -/
theorem common_dir [FiniteDimensional ℝ V] (E : Atlas V A X ι) (p q : Direction x) :
    ∃ (c : E.Based x) (u v : Sphere V), c.dir u = p ∧ c.dir v = q := by
  obtain ⟨r, hr⟩ := E.exists_small x
  obtain ⟨i, hp, hq⟩ := E.common (E.step p r) (E.step q r)
  obtain ⟨a, ha⟩ := hr.center (hr.dist_step p).le i hp
  let c : E.Based x := ⟨i, a, ha⟩
  obtain ⟨u, hu⟩ := (hr.mem_iff c p).mp (by rw [c.range_point]; exact hp)
  obtain ⟨v, hv⟩ := (hr.mem_iff c q).mp (by rw [c.range_point]; exact hq)
  exact ⟨c, u, v, hu, hv⟩

end Atlas
end Langlands.Geometry.Building.Link

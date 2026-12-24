import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.Geometry.Building.FacetClosureLipschitz
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

/-! # Directions as unit speed germs and their apartment representatives -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open AffineRootSystem Set

variable {X : Type*} [MetricSpace X] {x : X}

/-- A unit speed geodesic on an initial interval of positive length.
Values off that interval play no role. -/
structure Segment (x : X) where
  path : ℝ → X
  length : ℝ
  pos : 0 < length
  start : path 0 = x
  speed : ∀ s ∈ Icc 0 length, ∀ t ∈ Icc 0 length, dist (path s) (path t) = |s - t|

theorem Segment.radial (c : Segment x) {t : ℝ} (ht : t ∈ Icc 0 c.length) :
    dist (c.path t) x = t := by
  simpa only [c.start, sub_zero, abs_of_nonneg ht.1] using
    c.speed t ht 0 ⟨le_rfl, c.pos.le⟩

/-- Equality on some nondegenerate common initial interval. -/
def segmentSetoid (x : X) : Setoid (Segment x) where
  r c d := ∃ t : ℝ, 0 < t ∧ EqOn c.path d.path (Icc 0 t)
  iseqv := by
    refine ⟨fun c => ⟨1, one_pos, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro c d ⟨t, ht, h⟩
      exact ⟨t, ht, h.symm⟩
    · rintro c d e ⟨s, hs, h⟩ ⟨t, ht, k⟩
      exact ⟨min s t, lt_min hs ht, fun u hu => (h ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).trans
        (k ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)⟩

/-- The link point set, intrinsic to the pointed metric space. -/
def Direction (x : X) := Quotient (segmentSetoid x)

def Segment.germ (c : Segment x) : Direction x := Quotient.mk _ c

theorem Segment.germ_eq_iff (c d : Segment x) : c.germ = d.germ ↔
    ∃ t : ℝ, 0 < t ∧ EqOn c.path d.path (Icc 0 t) := Quotient.eq

/-- The model apartment sphere. -/
abbrev Sphere (V : Type*) [NormedAddCommGroup V] := {v : V // ‖v‖ = 1}

/-- Metric apartment hypotheses used for the link. The subcomplex condition concerns
closed *affine* facets, before taking directions. The chart indices may repeat apartments. -/
structure Atlas (V A X ι : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] where
  roots : Set (A →ᵃ[ℝ] ℝ)
  arrangement : IsLocallyFiniteReflectionArrangement roots
  invariant : ∀ w ∈ derivativeWeylGroup roots, ∀ v : V, ‖w v‖ = ‖v‖
  chart : ι → A → X
  isometry : ∀ i, Isometry (chart i)
  common : ∀ y z, ∃ i, y ∈ range (chart i) ∧ z ∈ range (chart i)
  change : ∀ i j, ∃ e ∈ extendedAffineWeylGroup roots,
    ∀ a b, chart i a = chart j b → e a = b
  subcomplex : ∀ i j a, chart i a ∈ range (chart j) →
    ∀ b ∈ facetClosure roots a, chart i b ∈ range (chart j)
  npc : Langlands.Geometry.Metric.KP.IsNonpositivelyCurved X

namespace Atlas

variable {V A ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] (E : Atlas V A X ι)

/-- An actual apartment chart through `x`, with its origin specified. -/
structure Based (x : X) where
  index : ι
  base : A
  at_base : E.chart index base = x

variable {E}

namespace Based

variable (c : E.Based x)

/-- Apartment coordinates centered at the point in question. -/
def point (v : V) : X := E.chart c.index (v +ᵥ c.base)

@[simp] theorem point_zero : c.point 0 = x := by simp [point, c.at_base]

theorem dist_point (v w : V) : dist (c.point v) (c.point w) = dist v w := by
  rw [point, point, (E.isometry _).dist_eq, dist_vadd_cancel_right]

theorem point_isometry : Isometry c.point := Isometry.of_dist_eq c.dist_point

theorem dist_base (v : V) : dist (c.point v) x = ‖v‖ := by
  simpa using c.dist_point v 0

theorem range_point : range c.point = range (E.chart c.index) := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact mem_range_self _
  · rintro ⟨a, rfl⟩
    exact ⟨a -ᵥ c.base, by simp [point]⟩

theorem speed (u : Sphere V) (s t : ℝ) : dist (c.point (s • u.val)) (c.point (t • u.val)) =
    |s - t| := by
  rw [c.dist_point, dist_eq_norm, ← sub_smul, norm_smul, u.property, mul_one, Real.norm_eq_abs]

theorem radial (u : Sphere V) {t : ℝ} (ht : 0 ≤ t) : dist (c.point (t • u.val)) x = t := by
  rw [c.dist_base, norm_smul, u.property, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]

def raySegment (u : Sphere V) : Segment x where
  path t := c.point (t • u.val)
  length := 1
  pos := one_pos
  start := by simp
  speed s _ t _ := c.speed u s t

/-- The spherical chart at `x`. -/
def dir (u : Sphere V) : Direction x := (c.raySegment u).germ

theorem dir_eq_iff (d : E.Based x) (u v : Sphere V) : c.dir u = d.dir v ↔
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Icc 0 t, c.point (s • u.val) = d.point (s • v.val) := by
  rw [dir, dir, Segment.germ_eq_iff]
  simp only [EqOn, raySegment]

theorem dir_injective : Function.Injective c.dir := by
  intro u v h
  obtain ⟨t, ht, he⟩ := (c.dir_eq_iff c u v).1 h
  exact Subtype.ext (smul_right_injective V ht.ne' (c.point_isometry.injective (he t ⟨ht.le, le_rfl⟩)))

/-- A point on a metric sphere in this apartment has unit radial coordinates. -/
theorem polar {y : X} {r : ℝ} (hr : 0 < r) (hy : dist y x = r)
    (h : y ∈ range c.point) : ∃ u : Sphere V, c.point (r • u.val) = y := by
  obtain ⟨v, rfl⟩ := h
  rw [c.dist_base] at hy
  refine ⟨⟨r⁻¹ • v, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, hy, inv_mul_cancel₀ hr.ne']
  · simp [smul_smul, hr.ne']

/-- Knowing the endpoint in a chart determines the entire segment there. -/
theorem realize (p : Segment x) (h : p.path p.length ∈ range c.point) :
    ∃ u : Sphere V, ∀ t ∈ Icc 0 p.length, p.path t = c.point (t • u.val) := by
  obtain ⟨u, hu⟩ := c.polar p.pos (p.radial ⟨p.pos.le, le_rfl⟩) h
  refine ⟨u, fun t ht => ?_⟩
  have hp := p.speed t ht p.length ⟨p.pos.le, le_rfl⟩
  apply Langlands.Geometry.Metric.KP.eq_of_dist_eq_of_dist_add_eq E.npc
    (x := x) (y := p.path p.length)
  · rw [dist_comm, p.radial ht, dist_comm, c.radial u ht.1]
  · rw [hp, ← hu, c.speed]
  · rw [dist_comm, p.radial ht, hp, dist_comm, p.radial ⟨p.pos.le, le_rfl⟩,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring

end Based

variable (E)

theorem through (x y : X) : ∃ c : E.Based x, y ∈ range c.point := by
  obtain ⟨i, ⟨a, ha⟩, hy⟩ := E.common x y
  exact ⟨⟨i, a, ha⟩, by rw [Based.range_point]; exact hy⟩

theorem covers (p : Direction x) : ∃ (c : E.Based x) (u : Sphere V), c.dir u = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨c, hc⟩ := E.through x (p.path p.length)
    obtain ⟨u, hu⟩ := c.realize p hc
    exact ⟨c, u, ((p.germ_eq_iff (c.raySegment u)).2 ⟨p.length, p.pos, fun _ ht => hu _ ht⟩).symm⟩

include E in
theorem empty_of_rank_zero (x : X) [Subsingleton V] : IsEmpty (Direction x) := by
  constructor
  intro p
  obtain ⟨_, u, _⟩ := E.covers p
  have h := u.property
  rw [Subsingleton.elim u.val 0, norm_zero] at h
  exact zero_ne_one h

end Atlas
end Langlands.Geometry.Building.Link

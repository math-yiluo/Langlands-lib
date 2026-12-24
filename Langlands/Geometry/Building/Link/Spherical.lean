import Langlands.Geometry.Building.Link.Comparison
import Langlands.Geometry.Building.Link.Coxeter

/-! # The spherical building of directions and opposition -/

noncomputable section

namespace Langlands.Geometry.Building.Link

open Real Set AffineRootSystem

variable {V A X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X}

def unitMap (w : V ≃ₗ[ℝ] V) (h : ∀ y, ‖w y‖ = ‖y‖) (u : Sphere V) : Sphere V :=
  ⟨w u.val, (h _).trans u.property⟩

/-- The metric spherical building axioms, allowing thin walls. The model is the
unit sphere with its angular distance and a finite orthogonal reflection group. -/
structure SphericalBuilding [FiniteDimensional ℝ V] {Y : Type*} [MetricSpace Y]
    (W : Subgroup (V ≃ₗ[ℝ] V)) (charts : Set (Sphere V → Y)) : Prop where
  cat : CATOne Y
  finite : Finite W
  orthogonal : ∀ w ∈ W, ∀ y, ‖w y‖ = ‖y‖
  generated : W = Subgroup.closure {w | w ∈ W ∧ ∃ (a : Module.Dual ℝ V) (v : V)
    (hv : a v = 2), w = Module.reflection hv}
  isometric : ∀ f ∈ charts, ∀ u v : Sphere V, dist (f u) (f v) =
    InnerProductGeometry.angle u.val v.val
  injective : ∀ f ∈ charts, Function.Injective f
  precomp : ∀ f ∈ charts, ∀ w, ∀ hw : w ∈ W, f ∘ unitMap w (orthogonal w hw) ∈ charts
  common : ∀ p q, ∃ f ∈ charts, p ∈ range f ∧ q ∈ range f
  compatible : ∀ f ∈ charts, ∀ g ∈ charts, ∃ w ∈ W,
    ∀ u v : Sphere V, f u = g v → w u.val = v.val

namespace Atlas

variable (E : Atlas V A X ι)

/-- All based apartment spheres, closed under changes of Weyl coordinates. -/
def spheres (x : X) : Set (Sphere V → Direction x) :=
  {f | ∃ (c : E.Based x) (w : V ≃ₗ[ℝ] V) (hw : w ∈ derivativeWeylGroup E.roots),
    f = c.dir ∘ unitMap w (E.invariant w hw)}

variable {E} (c : E.Based x)

theorem Based.mem_spheres : c.dir ∈ E.spheres x := ⟨c, 1, one_mem _, rfl⟩

theorem sphere_ranges (E : Atlas V A X ι) (x : X) :
    range '' E.spheres x = range (fun c : E.Based x => range c.dir) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨c, w, hw, rfl⟩, rfl⟩
    refine ⟨c, ?_⟩
    have hs : Function.Surjective (unitMap w (E.invariant w hw)) := by
      intro u
      refine ⟨unitMap w⁻¹ (E.invariant _ (inv_mem hw)) u, Subtype.ext ?_⟩
      exact w.apply_symm_apply _
    rw [Set.range_comp, hs.range_eq, Set.image_univ]
  · rintro _ ⟨d, rfl⟩
    exact ⟨_, d.mem_spheres, rfl⟩

variable [FiniteDimensional ℝ V]

/-- The link with its angular metric, including the empty unit sphere in rank zero. -/
theorem spherical [CompleteSpace X] (E : Atlas V A X ι) (x : X) :
    letI := E.angularMetric x
    SphericalBuilding (derivativeWeylGroup E.roots) (E.spheres x) := by
  let := E.angularMetric x
  refine ⟨E.catOne x, finite_weyl E.arrangement, E.invariant, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ((Subgroup.closure_le _).mpr ?_)
      ((Subgroup.closure_le _).mpr (fun _ h => h.1))
    rintro _ ⟨ψ, hψ, v, hv, rfl⟩
    exact Subgroup.subset_closure ⟨reflection_mem_derivativeWeylGroup hψ hv, ψ.linear, v, hv.1, rfl⟩
  · rintro _ ⟨d, w, hw, rfl⟩ u v
    let f : V →ₗᵢ[ℝ] V := ⟨w.toLinearMap, E.invariant _ hw⟩
    exact (d.angle_dir (unitMap w (E.invariant _ hw) u) (unitMap w (E.invariant _ hw) v)).trans
      (f.angle_map _ _)
  · rintro _ ⟨d, w, hw, rfl⟩ u v huv
    exact Subtype.ext (w.injective (congrArg Subtype.val (d.dir_injective huv)))
  · rintro _ ⟨d, w, hw, rfl⟩ k hk
    exact ⟨d, w * k, mul_mem hw hk, rfl⟩
  · intro p q
    obtain ⟨d, u, v, rfl, rfl⟩ := E.common_dir p q
    exact ⟨d.dir, d.mem_spheres, mem_range_self _, mem_range_self _⟩
  · rintro _ ⟨d, w, hw, rfl⟩ _ ⟨e, k, hk, rfl⟩
    obtain ⟨g, hg, h⟩ := d.transition_dir e
    refine ⟨k⁻¹ * (g * w), mul_mem (inv_mem hk) (mul_mem hg hw), fun u v huv => ?_⟩
    exact k.symm_apply_eq.mpr (h _ _ huv)

/-- Antipodal directions. -/
def Opposite (E : Atlas V A X ι) (p q : Direction x) : Prop := E.angle p q = π

def antipode (u : Sphere V) : Sphere V := ⟨-u.val, by rw [norm_neg, u.property]⟩

theorem Based.opposite_iff (u v : Sphere V) : E.Opposite (c.dir u) (c.dir v) ↔
    v = antipode u := by
  have he : E.angle (c.dir (antipode u)) (c.dir v) = π - E.angle (c.dir u) (c.dir v) := by
    rw [c.angle_dir, c.angle_dir]
    exact InnerProductGeometry.angle_neg_left _ _
  rw [Opposite, ← c.dir_injective.eq_iff, eq_comm (a := c.dir v), ← E.angle_zero_iff, he]
  exact ⟨fun h => sub_eq_zero.mpr h.symm, fun h => (sub_eq_zero.mp h).symm⟩

theorem opposite_iff {p q : Direction x} : E.Opposite p q ↔
    ∃ (d : E.Based x) (u : Sphere V), d.dir u = p ∧ d.dir (antipode u) = q := by
  constructor
  · intro h
    obtain ⟨d, u, v, rfl, rfl⟩ := E.common_dir p q
    exact ⟨d, u, rfl, congrArg d.dir ((d.opposite_iff u v).mp h).symm⟩
  · rintro ⟨d, u, rfl, rfl⟩
    exact (d.opposite_iff _ _).mpr rfl

/-- A pair of opposite relative-interior representatives. -/
def OppositeFaces (E : Atlas V A X ι) (F G : Set (Direction x)) : Prop :=
  ∃ p q : Direction x, E.face p = F ∧ E.face q = G ∧ E.Opposite p q

theorem Based.oppositeFaces_iff (u v : Sphere V) :
    E.OppositeFaces (E.face (c.dir u)) (E.face (c.dir v)) ↔
    E.face (c.dir v) = E.face (c.dir (antipode u)) := by
  constructor
  · rintro ⟨p, q, hp, hq, ho⟩
    have hmem {p : Direction x} {s : Sphere V} (he : E.face p = E.face (c.dir s)) :
        p ∈ range c.dir := c.face_subset (mem_range_self s) (he ▸ E.mem_face_self p)
    obtain ⟨s, rfl⟩ := hmem hp
    obtain ⟨t, rfl⟩ := hmem hq
    obtain rfl := (c.opposite_iff _ _).mp ho
    rw [← hq, c.face_eq_iff]
    intro a ha
    change SignType.sign (a (-s.val)) = SignType.sign (a (-u.val))
    rw [← neg_one_smul ℝ s.val, ← neg_one_smul ℝ u.val, map_smul a, map_smul a, smul_eq_mul,
      smul_eq_mul, sign_mul, sign_mul, (c.face_eq_iff _ _).mp hp a ha]
  · exact fun h => ⟨_, _, rfl, h.symm, (c.opposite_iff _ _).mpr rfl⟩

theorem Based.oppositeFaces_sign (u v : Sphere V) :
    E.OppositeFaces (E.face (c.dir u)) (E.face (c.dir v)) ↔
      ∀ a ∈ derivativeRoots E.roots, SignType.sign (a v.val) = SignType.sign (a (-u.val)) :=
  (c.oppositeFaces_iff u v).trans (c.face_eq_iff _ _)

theorem exists_opposite_face {F : Set (Direction x)} (hF : F ∈ E.faces x) :
    ∃ G ∈ E.faces x, E.OppositeFaces F G := by
  obtain ⟨p, rfl⟩ := hF
  obtain ⟨d, u, rfl⟩ := E.covers p
  exact ⟨_, ⟨d.dir (antipode u), rfl⟩, (d.oppositeFaces_iff _ _).mpr rfl⟩

end Atlas
end Langlands.Geometry.Building.Link

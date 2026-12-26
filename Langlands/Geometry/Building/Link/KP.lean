import Langlands.Geometry.Building.Link.Panel
import Langlands.Geometry.Building.Link.Spherical

/-! # Spherical links of the reduced Bruhat–Tits building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.Link

open AffineRootSystem

/-- Directions admitting a unit speed representative entirely in `Y` on its domain. -/
def germsIn {X : Type*} [MetricSpace X] (x : X) (Y : Set X) : Set (Direction x) :=
  {p | ∃ s : Segment x, s.germ = p ∧ ∀ t ∈ Icc 0 s.length, s.path t ∈ Y}

theorem Atlas.Based.germsIn_eq {V A X J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace A] [NormedAddTorsor V A] [MetricSpace X] {x : X} {E : Atlas V A X J}
    (c : E.Based x) : germsIn x (range (E.chart c.index)) = range c.dir := by
  rw [← c.range_point]
  ext p
  constructor
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨v, hv⟩ := c.realize s (hs _ ⟨s.pos.le, le_rfl⟩)
    exact ⟨v, ((s.germ_eq_iff (c.raySegment v)).mpr ⟨s.length, s.pos, hv⟩).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨c.raySegment v, rfl, fun t _ => mem_range_self (t • v.val)⟩

namespace Reduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G} (h : D.SatisfiesGroupAxioms)

open ValuationBuildingData
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

/-- The angular metric of the actual reduced quotient with its building distance. -/
abbrev linkMetric (x : D.base.ReducedBuilding) :
    letI := metric h; MetricSpace (Direction x) := by
  letI := metric h
  exact (atlas h).angularMetric x

/-- The full spherical structure, with the Weyl group of the entire affine root system. -/
theorem spherical (x : D.base.ReducedBuilding) :
    letI := metric h
    letI := linkMetric h x
    SphericalBuilding (derivativeWeylGroup D.base.affineRoots) ((atlas h).spheres x) := by
  let := metric h
  let := complete h
  exact (atlas h).spherical x

/-- The apartment images in the link are exactly the germs of the actual
apartments through the point of the reduced building. -/
theorem apartment_spheres (x : D.base.ReducedBuilding) :
    letI := metric h
    ∀ L : Set (Direction x), L ∈ range '' (atlas h).spheres x ↔
      ∃ Y, D.base.IsApartment Y ∧ x ∈ Y ∧ L = germsIn x Y := by
  let := metric h
  intro L
  rw [(atlas h).sphere_ranges]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (apartment_iff h _).mpr ⟨c.index, rfl⟩, ⟨c.base, c.at_base⟩, c.germsIn_eq.symm⟩
  · rintro ⟨Y, hY, hx, rfl⟩
    obtain ⟨g, rfl⟩ := (apartment_iff h _).mp hY
    obtain ⟨a, ha⟩ := hx
    let c : (atlas h).Based x := ⟨g, a, ha⟩
    exact ⟨c, c.germsIn_eq.symm⟩

theorem small_sphere (x : D.base.ReducedBuilding) :
    letI := metric h
    letI := linkMetric h x
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∃ e : Direction x ≃ᵤ Metric.sphere x t, ∀ s : Segment x, t ≤ s.length →
        (e s.germ).val = s.path t := by
  let := metric h
  let := linkMetric h x
  obtain ⟨r, hr⟩ := (atlas h).exists_small x
  exact ⟨r, hr.pos, fun _ ht htr => ⟨(hr.mono ht htr).uniformSphere,
    fun s hs => (hr.mono ht htr).step_segment s hs⟩⟩

theorem face_le_iff (x : D.base.ReducedBuilding) :
    letI := metric h
    ∀ (c : (atlas h).Based x) (u v : Sphere (TranslationSpace D.base.i)),
      (atlas h).face (c.dir u) ⊆ (atlas h).face (c.dir v) ↔
      ∀ α : relativeRoots D.base.i, SignType.sign (rootForm D.base.i α u.val) = 0 ∨
        SignType.sign (rootForm D.base.i α u.val) = SignType.sign (rootForm D.base.i α v.val) := by
  let := metric h
  exact fun c u v => (c.face_le_iff u v).trans (below_iff h _ _)

theorem chambersAbove_iff (x : D.base.ReducedBuilding) :
    letI := metric h
    ∀ (c : (atlas h).Based x) (u v : Sphere (TranslationSpace D.base.i)),
      (atlas h).face (c.dir v) ∈ (atlas h).chambersAbove ((atlas h).face (c.dir u)) ↔
      (∀ α : relativeRoots D.base.i, rootForm D.base.i α v.val ≠ 0) ∧
      (∀ α : relativeRoots D.base.i, SignType.sign (rootForm D.base.i α u.val) = 0 ∨
        SignType.sign (rootForm D.base.i α u.val) = SignType.sign (rootForm D.base.i α v.val)) := by
  let := metric h
  intro c u v
  rw [c.chambersAbove_iff, below_iff h, derivatives h]
  simp only [Regular, Set.forall_mem_range]

theorem opposite_iff (x : D.base.ReducedBuilding) :
    letI := metric h
    letI := linkMetric h x
    ∀ p q : Direction x, dist p q = Real.pi ↔ ∃ (c : (atlas h).Based x)
      (u : Sphere (TranslationSpace D.base.i)), c.dir u = p ∧ c.dir (Atlas.antipode u) = q := by
  let := metric h
  exact fun p q => Atlas.opposite_iff (E := atlas h) (p := p) (q := q)

theorem oppositeFaces_iff (x : D.base.ReducedBuilding) :
    letI := metric h
    ∀ (c : (atlas h).Based x) (u v : Sphere (TranslationSpace D.base.i)),
      (atlas h).OppositeFaces ((atlas h).face (c.dir u)) ((atlas h).face (c.dir v)) ↔
        ∀ α : relativeRoots D.base.i, SignType.sign (rootForm D.base.i α v.val) =
          SignType.sign (rootForm D.base.i α (-u.val)) := by
  let := metric h
  intro c u v
  rw [c.oppositeFaces_sign, derivatives h]
  exact Set.forall_mem_range

theorem thin_of_not_special (x : D.base.ReducedBuilding) (hx : ¬ D.base.IsSpecialPoint x) :
    letI := metric h
    ∃ P : Set (Direction x), (atlas h).IsPanel P ∧ (atlas h).Thin P := by
  let := metric h
  obtain ⟨c, _⟩ := (atlas h).through x x
  exact c.thin_of_not_special fun hs => hx ⟨c.index, c.base, c.at_base, hs⟩

theorem empty_faces (h0 : relativeRoots D.base.i = ∅) (x : D.base.ReducedBuilding) :
    letI := metric h
    (atlas h).faces x = ∅ ∧ (atlas h).chambers x = ∅ := by
  let := metric h
  have hempty := no_directions h h0 x
  have hf : (atlas h).faces x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨p, _⟩
    exact hempty.false p
  exact ⟨hf, Set.eq_empty_of_forall_notMem (fun C hC => Set.notMem_empty C (hf ▸ hC.1))⟩

end Reduced
end Langlands.Geometry.Building.Link

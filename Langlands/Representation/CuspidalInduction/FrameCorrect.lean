import Langlands.Representation.CuspidalInduction.FrameChange

/-! Remove the middle factor from the connected change of apartment
at any chosen point of the common cell. The correction fixes its full
affine span and preserves both sign subgroups. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

open Langlands.GroupScheme.RealTorusSpace
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)

variable (r : ℝ≥0)
    (n : normalizerPoints D.i) (e : n • C.a ∈ facet (cuts D L) B.a)
    (fix : ∀ z ∈ facet (cuts D L) C.a, C.g⁻¹ * (B.g * n.val) ∈ D.parahoricAt z)
    {y : D.Apartment} (hy : y ∈ facet (cuts D L) C.a)

include h fix hy in
theorem correct :
    ∃ l ∈ middle D.i C.v ⊓ D.parahoricAt y,
      GermProduct ((Z h).moyPrasadPlus y r) (middle D.i C.v ⊓ (Z h).moyPrasadPlus y r)
        (positive D.i C.v) (positive D.i (-C.v)) (C.g⁻¹ * (B.g * n.val) * l⁻¹) ∧
      ∀ z ∈ C.plane, l⁻¹ • D.apartmentMap z = D.apartmentMap z := by
  have gen : General D (vectorSpan ℝ (facet (cuts D L) y)) C.v := by
    rw [facet_eq_of_mem hy]; exact C.general
  have germ : ∀ᶠ t : ℝ in 𝓝[>] 0, (C.g⁻¹ * (B.g * n.val)) • track D y C.v t = track D y C.v t := by
    filter_upwards [(tangent h gen.1).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t ht
    rw [facet_eq_of_mem hy] at ht
    exact (parahoric_fixed h (fix _ ht)).2
  obtain ⟨l,hl,grp,_⟩ := adjusted h y C.v r (fix y hy) germ
  refine ⟨l,hl,grp,fun z hz => ?_⟩
  apply middle_fixed h y C.v ((middle D.i C.v ⊓ D.parahoricAt y).inv_mem hl)
  apply plane_direction gen
  rw [facet_eq_of_mem hy]
  exact hz

theorem move_root (v : TranslationSpace D.i) (p : ℝ → Prop) :
    MovesGroup (B.g * n.val * C.g⁻¹) (C.subgroup (roots D.i p v))
      (B.subgroup (roots D.i p (translationAction D.i n v))) :=
  ((B.move _).mul (transports D.i n p v)).mul (C.move _).inv

include e in
theorem move_middle :
    MovesGroup (B.g * n.val * C.g⁻¹) (C.subgroup (middle D.i C.v))
      (B.subgroup (middle D.i B.v)) := by
  have gen := (C.plane_map B n e).2
  have eq := same_zero (gen.2 _ B.general.1) (B.general.2 _ gen.1)
  rw [← eq]
  exact ((B.move _).mul ((central D.i n).sup
    (transports D.i n (· = 0) C.v))).mul (C.move _).inv

include e in
theorem maps {l : rationalPoints G}
    (fl : ∀ z ∈ C.plane, l⁻¹ • D.apartmentMap z = D.apartmentMap z) :
    ∀ p ∈ C.points, (B.g * n.val * l⁻¹ * C.g⁻¹) • p ∈ B.points := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨n • z,(C.plane_map B n e).1 z hz,?_⟩
  unfold chartAt
  rw [mul_smul,inv_smul_smul,mul_smul,fl z hz,mul_smul,D.normalizer_smul_apartmentMap]

end Frame
end CuspidalInduction.RootMotion.Actual

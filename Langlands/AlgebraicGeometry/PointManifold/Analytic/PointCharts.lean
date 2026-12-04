import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families
import Langlands.AlgebraicGeometry.PointManifold.Analytic.SmoothAffineManifold
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Regular charts at complex points of smooth schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Set Filter Topology
open _root_.AlgebraicGeometry
open scoped ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-- A smooth morphism is smooth of some relative dimension on an affine open neighbourhood of
every point. -/
theorem exists_affineOpen_smoothOfRelativeDimension {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    (x : X) : ∃ (n : ℕ) (V : X.Opens), IsAffineOpen V ∧ x ∈ V ∧
      SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hxV, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨I, J, hJ, hI, ⟨P⟩⟩ := hs.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  have hres : SmoothOfRelativeDimension n (f.resLE U V e) := by
    have : IsAffine U := hU
    have : IsAffine V := hV
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    have hP := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)
    exact ((RingHom.locally_respectsIso hP).arrow_mk_iso_iff (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of hP _ hn)
  have hV' : SmoothOfRelativeDimension n (V.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f e]
    simpa using (inferInstance : SmoothOfRelativeDimension (n + 0) (f.resLE U V e ≫ U.ι))
  exact ⟨n, V, hV, hxV, hV'⟩

variable {X : Over (Spec (CommRingCat.of ℂ))} {d : ℕ}

/-- Points of an open subscheme are determined by their images. -/
theorem openOverι_cancel {U : X.left.Opens} {z₁ z₂ : RationalPoint ℂ (openOver ℂ X U)}
    (h : z₁ ≫ openOverι ℂ X U = z₂ ≫ openOverι ℂ X U) : z₁ = z₂ := by
  have h' : z₁.left ≫ U.ι = z₂.left ≫ U.ι := congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_mono U.ι).1 h')

/-- A regular chart at the complex points of a scheme over `ℂ`: an affine open subscheme with a
regular chart of its points, and one point of it. -/
structure PointChart (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) where
  /-- The affine open subscheme. -/
  U : X.left.Opens
  [isAffine : IsAffine U]
  /-- The regular chart on its points. -/
  chart : Analytic.RegularChart ℂ (openOver ℂ X U) d
  /-- A point of the open subscheme, used as a default value. -/
  base : RationalPoint ℂ (openOver ℂ X U)

attribute [instance] PointChart.isAffine

namespace PointChart

variable (c : PointChart X d)

/-- The lift of a point to the open subscheme, when it lies there. -/
def lift (y : RationalPoint ℂ X) : RationalPoint ℂ (openOver ℂ X c.U) := by
  classical
  exact if h : y.left (IsLocalRing.closedPoint ℂ) ∈ c.U then
    (exists_rationalPoint_lift c.U y h).choose else c.base

theorem lift_spec {y : RationalPoint ℂ X} (h : y.left (IsLocalRing.closedPoint ℂ) ∈ c.U) :
    c.lift y ≫ openOverι ℂ X c.U = y := by
  simp only [lift, h, ↓reduceDIte]
  exact (exists_rationalPoint_lift c.U y h).choose_spec

theorem lift_comp (z : RationalPoint ℂ (openOver ℂ X c.U)) :
    c.lift (z ≫ openOverι ℂ X c.U) = z :=
  openOverι_cancel (c.lift_spec (mem_of_openOverι c.U z))

/-- The source of the chart: points of the open subscheme in the source of the regular chart. -/
def source : Set (RationalPoint ℂ X) :=
  {y | y.left (IsLocalRing.closedPoint ℂ) ∈ c.U ∧
    rationalPointEquiv ℂ _ (c.lift y) ∈ c.chart.homeomorph.source}

/-- The chart coordinates of a point. -/
def toCoord (y : RationalPoint ℂ X) : Fin d → ℂ :=
  c.chart.homeomorph (rationalPointEquiv ℂ _ (c.lift y))

/-- The point with given chart coordinates. -/
def ofCoord (v : Fin d → ℂ) : RationalPoint ℂ X :=
  (rationalPointEquiv ℂ _).symm (c.chart.homeomorph.symm v) ≫ openOverι ℂ X c.U

theorem lift_ofCoord (v : Fin d → ℂ) :
    c.lift (c.ofCoord v) = (rationalPointEquiv ℂ _).symm (c.chart.homeomorph.symm v) :=
  c.lift_comp _

theorem ofCoord_toCoord {y : RationalPoint ℂ X} (hy : y ∈ c.source) :
    c.ofCoord (c.toCoord y) = y := by
  rw [ofCoord, toCoord, c.chart.homeomorph.left_inv hy.2, Equiv.symm_apply_apply]
  exact c.lift_spec hy.1

theorem toCoord_ofCoord {v : Fin d → ℂ} (hv : v ∈ c.chart.homeomorph.target) :
    c.toCoord (c.ofCoord v) = v := by
  rw [toCoord, lift_ofCoord, Equiv.apply_symm_apply, c.chart.homeomorph.right_inv hv]

theorem ofCoord_mem_source {v : Fin d → ℂ} (hv : v ∈ c.chart.homeomorph.target) :
    c.ofCoord v ∈ c.source := by
  refine ⟨mem_of_openOverι c.U _, ?_⟩
  rw [lift_ofCoord, Equiv.apply_symm_apply]
  exact c.chart.homeomorph.map_target hv

theorem toCoord_mem_target {y : RationalPoint ℂ X} (hy : y ∈ c.source) :
    c.toCoord y ∈ c.chart.homeomorph.target :=
  c.chart.homeomorph.map_source hy.2

theorem isOpenEmbedding_openOverι :
    IsOpenEmbedding (fun z : RationalPoint ℂ (openOver ℂ X c.U) => z ≫ openOverι ℂ X c.U) := by
  have : IsOpenImmersion (openOverι ℂ X c.U).left := inferInstanceAs (IsOpenImmersion c.U.ι)
  exact isOpenEmbedding_rationalSchemePointMap ℂ (openOverι ℂ X c.U)

theorem continuousAt_lift {y : RationalPoint ℂ X}
    (hy : y.left (IsLocalRing.closedPoint ℂ) ∈ c.U) : ContinuousAt c.lift y := by
  rw [c.isOpenEmbedding_openOverι.isInducing.continuousAt_iff]
  refine continuousAt_id.congr ?_
  filter_upwards [(isOpen_setOf_mem c.U).mem_nhds hy] with y' hy'
  exact (c.lift_spec hy').symm

theorem isOpen_source : IsOpen c.source := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 : ∀ᶠ y' in 𝓝 y, y'.left (IsLocalRing.closedPoint ℂ) ∈ c.U :=
    (isOpen_setOf_mem c.U).mem_nhds hy.1
  have h2 : ∀ᶠ y' in 𝓝 y, rationalPointEquiv ℂ _ (c.lift y') ∈ c.chart.homeomorph.source :=
    (continuous_rationalPointEquiv.continuousAt.comp (c.continuousAt_lift hy.1)).preimage_mem_nhds
      (c.chart.homeomorph.open_source.mem_nhds hy.2)
  filter_upwards [h1, h2] with y' h1 h2
  exact ⟨h1, h2⟩

theorem continuousAt_toCoord {y : RationalPoint ℂ X} (hy : y ∈ c.source) :
    ContinuousAt c.toCoord y := by
  have h1 : ContinuousAt (fun y' => rationalPointEquiv ℂ (openOver ℂ X c.U) (c.lift y')) y :=
    ContinuousAt.comp (g := rationalPointEquiv ℂ (openOver ℂ X c.U)) (f := c.lift)
      continuous_rationalPointEquiv.continuousAt (c.continuousAt_lift hy.1)
  exact ContinuousAt.comp (g := c.chart.homeomorph)
    (f := fun y' => rationalPointEquiv ℂ (openOver ℂ X c.U) (c.lift y'))
    (c.chart.homeomorph.continuousAt hy.2) h1

theorem continuousOn_toCoord : ContinuousOn c.toCoord c.source := fun _ hy =>
  (c.continuousAt_toCoord hy).continuousWithinAt

/-- The inverse chart is a regular `C²` family. -/
theorem regularC2At_ofCoord {v : Fin d → ℂ} (hv : v ∈ c.chart.homeomorph.target) :
    RegularC2At c.ofCoord v :=
  (regularC2At_chart_symm c.chart hv).comp_hom (openOverι ℂ X c.U)

theorem continuousAt_ofCoord {v : Fin d → ℂ} (hv : v ∈ c.chart.homeomorph.target) :
    ContinuousAt c.ofCoord v :=
  (c.regularC2At_ofCoord hv).continuousAt

theorem continuousOn_ofCoord : ContinuousOn c.ofCoord c.chart.homeomorph.target := fun _ hv =>
  (c.continuousAt_ofCoord hv).continuousWithinAt

/-- Chart coordinates are `C²` along a regular `C²` family. -/
theorem _root_.Langlands.AlgebraicGeometry.PointManifold.RegularC2At.contDiffAt_toCoord
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] {y : T → RationalPoint ℂ X} {t₀ : T}
    (hy : RegularC2At y t₀) (hs : y t₀ ∈ c.source) :
    ContDiffAt ℂ 2 (fun t => c.toCoord (y t)) t₀ := by
  have hev := hy.eventually_mem hs.1
  have hz : ∀ᶠ t in 𝓝 t₀, c.lift (y t) ≫ openOverι ℂ X c.U = y t := by
    filter_upwards [hev] with t ht
    exact c.lift_spec ht
  have hreg : RegularC2At (fun t => c.lift (y t)) t₀ :=
    regularC2At_openOver (show IsAffineOpen c.U from c.isAffine) hz
      fun a => hy.contDiffAt a hs.1
  exact hreg.contDiffAt_chart c.chart hs.2

end PointChart

/-- Every complex point of a smooth scheme over `ℂ` lies in the source of a regular chart. -/
theorem exists_pointChart [Smooth X.hom] (x : RationalPoint ℂ X) :
    ∃ (d : ℕ) (c : PointChart X d), x ∈ c.source := by
  obtain ⟨d, V, hV, hxV, hd⟩ :=
    exists_affineOpen_smoothOfRelativeDimension X.hom (x.left (IsLocalRing.closedPoint ℂ))
  have : IsAffine V := hV
  have hd' : SmoothOfRelativeDimension d (openOver ℂ X V).hom := hd
  obtain ⟨x', hx'⟩ := exists_rationalPoint_lift V x hxV
  let atlas := Analytic.smoothAffineRegularAtlas ℂ (openOver ℂ X V) d hd'
  let c : PointChart X d :=
    { U := V
      chart := atlas.chartAt (rationalPointEquiv ℂ _ x')
      base := x' }
  refine ⟨d, c, hxV, ?_⟩
  have hl : c.lift x = x' := by
    rw [← hx']
    exact c.lift_comp x'
  rw [hl]
  exact atlas.mem_source _

end Langlands.AlgebraicGeometry.PointManifold

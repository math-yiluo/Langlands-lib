import Langlands.Endoscopy.MW.KStable
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.FieldPoints
import Langlands.GroupScheme.InnerAutomorphismHom
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Descent of real points across a twisted K-space frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))}

theorem point_injective : Function.Injective (fun x : rationalPoints G => G.constantPoint x (barSpec ℝ)) := by
  intro x y h
  have := FieldPoints.effectiveEpi_specMap ℝ (AlgebraicClosure ℝ)
  apply Over.OverMorphism.ext
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap ℝ (AlgebraicClosure ℝ))))]
  exact congrArg CommaMorphism.left h

theorem fixed_point (z : GeometricPoints G) (hz : ∀ σ : Gamma, galArrow σ ≫ z = z) :
    ∃! x : rationalPoints G, G.constantPoint x (barSpec ℝ) = z := by
  let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    FiniteDimensional.of_injective f.toLinearMap f.injective
  obtain ⟨x, hx⟩ := TorusDensity.exists_rationalPoint_of_fixed G.X z.left z.w
    (fun σ => congrArg CommaMorphism.left (hz σ))
  have he : G.constantPoint x (barSpec ℝ) = z := Over.OverMorphism.ext hx
  exact ⟨x, he, fun _ h => point_injective (h.trans he.symm)⟩

theorem act_mul (θ : G ≅ G) (g h x : GeometricPoints G) :
    twistedAction θ (g * h) x = twistedAction θ g (twistedAction θ h x) := by
  simp only [twistedAction, MonObj.mul_comp, mul_inv_rev, mul_assoc]

theorem act_one (θ : G ≅ G) (x : GeometricPoints G) : twistedAction θ 1 x = x := by
  rw [twistedAction, MonObj.one_comp, inv_one, one_mul, mul_one]

theorem gal_act (θ : G ≅ G) (g x : GeometricPoints G) (σ : Gamma) :
    galArrow σ ≫ twistedAction θ g x =
      twistedAction θ (galArrow σ ≫ g) (galArrow σ ≫ x) := by
  simp only [twistedAction, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

theorem point_act (θ : G ≅ G) (g x : rationalPoints G) :
    G.constantPoint (twistedAction θ g x) (barSpec ℝ) =
      twistedAction θ (G.constantPoint g _) (G.constantPoint x _) := by
  simp only [twistedAction, constantPoint, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

variable (K : KSpace) (i j : K.family.Index)

/-- Projected cocycle for descent from component `j` in the chart at `i`. -/
def u (σ : Gamma) : K.Geo i := (K.family.component i).project (K.frame.u i j σ)

abbrev change : K.Geo j ≃* K.Geo i := (K.frame.ψ i j).toFun (𝟙 _)
abbrev chart : K.Geo j ≃ K.Geo i := K.maps.transport i j (𝟙 _)

theorem u_mul (σ τ : Gamma) : u K i j (σ * τ) = u K i j σ * (galArrow σ ≫ u K i j τ) := by
  simp only [u, Component.project, (K.cocycle i j).2, MonObj.mul_comp, Category.assoc]

theorem change_gal (x : K.Geo j) (σ : Gamma) :
    change K i j (galArrow σ ≫ x) = u K i j σ * (galArrow σ ≫ change K i j x) * (u K i j σ)⁻¹ := by
  have h := K.frame.inner i j σ (𝟙 _) (galArrow σ ≫ x)
  have hn := (K.frame.ψ i j).naturality (galArrow σ) (𝟙 _) x
  rw [Category.comp_id] at hn
  rw [Category.id_comp, Category.id_comp, hn, MulAut.conj_apply] at h
  exact h

theorem chart_apply (x : K.Geo j) : chart K i j x = change K i j x * K.maps.shift i j := by
  change change K i j x * (𝟙 _ ≫ K.maps.shift i j) = _
  rw [Category.id_comp]

theorem chart_gal (x : K.Geo j) (σ : Gamma) :
    chart K i j (galArrow σ ≫ x) =
      twistedAction (K.θ i) (u K i j σ) (galArrow σ ≫ chart K i j x) := by
  have h : K.maps.shift i j * (u K i j σ ≫ (K.θ i).hom.hom.hom) =
      u K i j σ * (galArrow σ ≫ K.maps.shift i j) := K.maps.descent i j σ
  rw [chart_apply, chart_apply, change_gal, twistedAction, MonObj.comp_mul]
  have hs : galArrow σ ≫ K.maps.shift i j = (u K i j σ)⁻¹ *
      (K.maps.shift i j * (u K i j σ ≫ (K.θ i).hom.hom.hom)) := by rw [h, inv_mul_cancel_left]
  rw [hs]
  group

theorem chart_act (g x : K.Geo j) :
    chart K i j (twistedAction (K.θ j) g x) =
      twistedAction (K.θ i) (change K i j g) (chart K i j x) := by
  have h := K.maps.intertwine i j (𝟙 _) g
  rw [Category.id_comp] at h
  rw [chart_apply, chart_apply, twistedAction, twistedAction, map_mul, map_mul, map_inv]
  simp only [mul_assoc]
  congr 2
  exact inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, h, mul_inv_cancel_right])

/-- Group and twisted-space coordinates of rational points of component `j`. -/
def changePoint (x : (K.family.component j).points) : K.Geo i :=
  change K i j ((K.family.component j).G.constantPoint x _)

def chartPoint (x : (K.family.component j).points) : K.Geo i :=
  chart K i j ((K.family.component j).G.constantPoint x _)

theorem chartPoint_injective : Function.Injective (chartPoint K i j) :=
  (chart K i j).injective.comp point_injective

theorem rational_act (g x : (K.family.component j).points) :
    chartPoint K i j (twistedAction (K.θ j) g x) =
      twistedAction (K.θ i) (changePoint K i j g) (chartPoint K i j x) := by
  rw [chartPoint, point_act, chart_act]
  rfl

theorem changePoint_gal (x : (K.family.component j).points) (σ : Gamma) :
    changePoint K i j x = u K i j σ * (galArrow σ ≫ changePoint K i j x) * (u K i j σ)⁻¹ := by
  simpa only [changePoint, constantPoint_naturality] using change_gal K i j
    ((K.family.component j).G.constantPoint x _) σ

theorem chartPoint_gal (x : (K.family.component j).points) (σ : Gamma) :
    chartPoint K i j x = twistedAction (K.θ i) (u K i j σ) (galArrow σ ≫ chartPoint K i j x) := by
  simpa only [chartPoint, constantPoint_naturality] using chart_gal K i j
    ((K.family.component j).G.constantPoint x _) σ

theorem descend_group (z : K.Geo i)
    (hz : ∀ σ : Gamma, z = u K i j σ * (galArrow σ ≫ z) * (u K i j σ)⁻¹) :
    ∃! x, changePoint K i j x = z := by
  obtain ⟨w, rfl⟩ := (change K i j).surjective z
  have hf (σ : Gamma) : galArrow σ ≫ w = w :=
    (change K i j).injective ((change_gal K i j w σ).trans (hz σ).symm)
  simpa only [changePoint, EmbeddingLike.apply_eq_iff_eq] using fixed_point w hf

theorem descend_space (z : K.Geo i)
    (hz : ∀ σ : Gamma, z = twistedAction (K.θ i) (u K i j σ) (galArrow σ ≫ z)) :
    ∃! x, chartPoint K i j x = z := by
  obtain ⟨w, rfl⟩ := (chart K i j).surjective z
  have hf (σ : Gamma) : galArrow σ ≫ w = w :=
    (chart K i j).injective ((chart_gal K i j w σ).trans (hz σ).symm)
  simpa only [chartPoint, EmbeddingLike.apply_eq_iff_eq] using fixed_point w hf

/-- Distinct components have distinct projected classes in every base chart. -/
theorem unique_component (k : K.family.Index) (g : K.Geo i)
    (hg : ∀ σ : Gamma, u K i k σ = g * u K i j σ * (galArrow σ ≫ g)⁻¹) : j = k := by
  have hfix : FixedImage (K.family.component i) (K.θ i) (K.frame.u i j) := by
    refine ⟨K.maps.shift i j, fun σ => ?_⟩
    rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    exact K.maps.descent i j σ
  apply (K.enumerate i _ (K.cocycle i j) hfix).unique _ ⟨g, hg⟩
  exact ⟨1, fun σ => by rw [MonObj.comp_one, inv_one, one_mul, mul_one]⟩

end Langlands.Endoscopy.GeometricTransfer.KFrame

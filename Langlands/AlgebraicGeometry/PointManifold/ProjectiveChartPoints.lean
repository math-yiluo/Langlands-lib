import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints
import Langlands.AlgebraicGeometry.PointManifold.Analytic.SmoothAffineManifold
import Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateEvaluation
import Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Complex points of projective space in homogeneous coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints

open PointTopology ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra rationalSchemeTopology

variable (N : ℕ)

/-- Projective `N`-space over `Spec ℂ`, as an object over the base. -/
abbrev projectiveOver : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (projectiveSpaceToSpec ℂ N)

/-- The coordinate ring of the `j`-th standard affine chart of projective `N`-space. -/
abbrev ChartAlgebra (j : Fin (N + 1)) : Type :=
  Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X j)

/-- The `j`-th standard affine chart, as a scheme over `Spec ℂ`. -/
abbrev chartScheme (j : Fin (N + 1)) : Over (Spec (CommRingCat.of ℂ)) :=
  ringTest ℂ (ChartAlgebra N j)

theorem smooth_chartScheme (j : Fin (N + 1)) :
    SmoothOfRelativeDimension N (chartScheme N j).hom := by
  change SmoothOfRelativeDimension N
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartAlgebra N j))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension N)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

/-- The open immersion of the `j`-th standard affine chart into projective space. -/
def chartInclusion (j : Fin (N + 1)) : chartScheme N j ⟶ projectiveOver N :=
  Over.homMk (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X j)
      (_root_.AlgebraicGeometry.ProjSpace.X_mem_one ℂ N j) Nat.one_pos)
    (_root_.AlgebraicGeometry.ProjSpace.awayι_comp_π ℂ N j)

theorem etale_chartInclusion (j : Fin (N + 1)) : Etale (chartInclusion N j).left := by
  change Etale (Proj.awayι _ _ _ _)
  infer_instance

/-- The algebra map of the `j`-th chart evaluating at the vector `u` with its `j`-th coordinate
replaced by `1`. -/
def chartMap (j : Fin (N + 1)) (u : Fin (N + 1) → ℂ) : ChartAlgebra N j →ₐ[ℂ] ℂ :=
  coordinateChartMap N (Function.update u j 1) j (by simp)

@[simp]
theorem chartMap_ratio (j k : Fin (N + 1)) (u : Fin (N + 1) → ℂ) :
    chartMap N j u (_root_.AlgebraicGeometry.ProjSpace.ratio ℂ N j k) =
      Function.update u j 1 k := by
  rw [chartMap, coordinateChartMap_ratio]
  simp

/-- The complex point of the `j`-th chart whose affine coordinates are the `u k`, `k ≠ j`. -/
def chartPointOf (j : Fin (N + 1)) (u : Fin (N + 1) → ℂ) : RationalPoint ℂ (chartScheme N j) :=
  (rationalPointEquiv ℂ (chartScheme N j)).symm
    ((affineRingPointEquiv ℂ (ChartAlgebra N j) ℂ).symm (chartMap N j u))

/-- The regular function `X k / X j` on the `j`-th chart. -/
def chartRatio (j k : Fin (N + 1)) : AffineCoordinateRing ℂ (chartScheme N j) :=
  (spectrumCoordinateAlgEquiv ℂ (ChartAlgebra N j)).symm
    (_root_.AlgebraicGeometry.ProjSpace.ratio ℂ N j k)

/-- Evaluation of a regular function on the `j`-th chart at its complex points. -/
def chartEval (j : Fin (N + 1)) (a : AffineCoordinateRing ℂ (chartScheme N j))
    (p : RationalPoint ℂ (chartScheme N j)) : ℂ :=
  Analytic.regularEvaluation (rationalPointEquiv ℂ (chartScheme N j) p) a

theorem regularEvaluation_spectrum {B : Type} [CommRing B] [Algebra ℂ B]
    (p : RingPoint ℂ (ringTest ℂ B) ℂ) (a : AffineCoordinateRing ℂ (ringTest ℂ B)) :
    Analytic.regularEvaluation p a =
      affineRingPointEquiv ℂ B ℂ p (spectrumCoordinateAlgEquiv ℂ B a) :=
  congrArg (fun q : AlgPoint ℂ (AffineCoordinateRing ℂ (ringTest ℂ B)) ℂ => q a)
    (affineSchemePointEquiv_spectrum ℂ ℂ B p)

theorem chartEval_chartPointOf (j : Fin (N + 1)) (a : AffineCoordinateRing ℂ (chartScheme N j))
    (u : Fin (N + 1) → ℂ) :
    chartEval N j a (chartPointOf N j u) =
      chartMap N j u (spectrumCoordinateAlgEquiv ℂ (ChartAlgebra N j) a) := by
  rw [chartEval, chartPointOf, Equiv.apply_symm_apply, regularEvaluation_spectrum,
    Equiv.apply_symm_apply]

theorem chartEval_ratio_chartPointOf (j k : Fin (N + 1)) (u : Fin (N + 1) → ℂ) :
    chartEval N j (chartRatio N j k) (chartPointOf N j u) = Function.update u j 1 k := by
  rw [chartEval_chartPointOf, chartRatio, AlgEquiv.apply_symm_apply, chartMap_ratio]

theorem contMDiff_chartEval (j : Fin (N + 1)) (a : AffineCoordinateRing ℂ (chartScheme N j)) :
    letI := smoothSchemePointCharts (smooth_chartScheme N j)
    ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ) ω (chartEval N j a) := by
  let := smoothSchemePointCharts (smooth_chartScheme N j)
  let := Analytic.smoothAffineChartedSpace ℂ (chartScheme N j) N (smooth_chartScheme N j)
  have h := (Analytic.smoothAffine_contMDiff_regularEvaluation ℂ (chartScheme N j) N
    (smooth_chartScheme N j) a).comp
      (smoothAffineRationalPointDiffeomorph (smooth_chartScheme N j)).contMDiff
  convert h using 1
  funext p
  simp only [Function.comp_apply, smoothAffineRationalPointDiffeomorph_apply, chartEval]

theorem contDiff_chartMap (j : Fin (N + 1)) (b : ChartAlgebra N j) :
    ContDiff ℂ ω (fun u : Fin (N + 1) → ℂ => chartMap N j u b) := by
  have hb : b ∈ Algebra.adjoin ℂ (Set.range (_root_.AlgebraicGeometry.ProjSpace.ratio ℂ N j)) := by
    rw [_root_.AlgebraicGeometry.ProjSpace.adjoin_range_ratio]
    trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp only [chartMap_ratio]
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self]
      exact contDiff_const
    · simp only [Function.update_of_ne hk]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) k).contDiff
  | algebraMap r =>
    simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact contDiff_const
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y _ _ hx hy =>
    simp only [map_mul]
    exact hx.mul hy

theorem contMDiff_chartPointOf (j : Fin (N + 1)) :
    letI := smoothSchemePointCharts (smooth_chartScheme N j)
    ContMDiff 𝓘(ℂ, Fin (N + 1) → ℂ) 𝓘(ℂ, Fin N → ℂ) ω (chartPointOf N j) := by
  let := smoothSchemePointCharts (smooth_chartScheme N j)
  let := Analytic.smoothAffineChartedSpace ℂ (chartScheme N j) N (smooth_chartScheme N j)
  let D := smoothAffineRationalPointDiffeomorph (smooth_chartScheme N j)
  have h : ContMDiff 𝓘(ℂ, Fin (N + 1) → ℂ) 𝓘(ℂ, Fin N → ℂ) ω
      (fun u => D (chartPointOf N j u)) := by
    apply ((Analytic.smoothAffineRegularAtlas ℂ (chartScheme N j) N
      (smooth_chartScheme N j)).contMDiff_iff_regularAnalytic 𝓘(ℂ, Fin (N + 1) → ℂ) _).mpr
    intro a
    have heq : (fun u => Analytic.regularEvaluation (D (chartPointOf N j u)) a) =
        fun u => chartMap N j u (spectrumCoordinateAlgEquiv ℂ (ChartAlgebra N j) a) := by
      funext u
      rw [smoothAffineRationalPointDiffeomorph_apply]
      exact chartEval_chartPointOf N j a u
    rw [heq]
    exact (contDiff_chartMap N j _).contMDiff
  have h' := D.symm.contMDiff.comp h
  convert h' using 1
  funext u
  simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]

theorem chartEval_comp_chartPointOf (j k : Fin (N + 1)) (hk : k ≠ j) :
    chartEval N j (chartRatio N j k) ∘ chartPointOf N j = fun u => u k := by
  funext u
  rw [Function.comp_apply, chartEval_ratio_chartPointOf, Function.update_of_ne hk]

/-- The complex point of projective space with homogeneous coordinates `v`, computed in the
chart `j` where `v j ≠ 0`. -/
def chartProjPoint (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) (hj : v j ≠ 0) :
    RationalPoint ℂ (projectiveOver N) :=
  Over.homMk (chartPoint N j (coordinateChartMap N v j hj)) (chartPoint_comp_toSpec N j _)

/-- The point does not depend on the chart used to compute it. -/
theorem chartProjPoint_eq (v : Fin (N + 1) → ℂ) (i j : Fin (N + 1)) (hi : v i ≠ 0)
    (hj : v j ≠ 0) : chartProjPoint N v i hi = chartProjPoint N v j hj := by
  apply Over.OverMorphism.ext
  have he :=
    _root_.AlgebraicGeometry.ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq
      ℂ N ℂ v i j (isUnit_iff_ne_zero.mpr hi) (isUnit_iff_ne_zero.mpr hj)
      (coordinateChartMap N v i hi) (coordinateChartMap N v j hj)
      (fun k => by rw [coordinateChartMap_ratio, div_mul_cancel₀ _ hi])
      (fun k => by rw [coordinateChartMap_ratio, div_mul_cancel₀ _ hj])
  exact he

/-- Proportional homogeneous coordinates give the same point. -/
theorem chartProjPoint_smul (v : Fin (N + 1) → ℂ) (c : ℂ) (j : Fin (N + 1))
    (hcj : (c • v) j ≠ 0) (hj : v j ≠ 0) :
    chartProjPoint N (c • v) j hcj = chartProjPoint N v j hj := by
  apply Over.OverMorphism.ext
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hcj
  have he :=
    _root_.AlgebraicGeometry.ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq
      ℂ N ℂ v j j (isUnit_iff_ne_zero.mpr hj) (isUnit_iff_ne_zero.mpr hj)
      (coordinateChartMap N (c • v) j hcj) (coordinateChartMap N v j hj)
      (fun k => by
        rw [coordinateChartMap_ratio]
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp)
      (fun k => by rw [coordinateChartMap_ratio, div_mul_cancel₀ _ hj])
  exact he

theorem chartCoordinates_coordinateChartMap (v : Fin (N + 1) → ℂ) (j : Fin (N + 1))
    (hj : v j ≠ 0) : chartCoordinates N j (coordinateChartMap N v j hj) = (v j)⁻¹ • v := by
  funext k
  simp [chartCoordinates, div_eq_inv_mul]

/-- Equal points have proportional homogeneous coordinates. -/
theorem exists_smul_eq_of_chartProjPoint_eq (v w : Fin (N + 1) → ℂ) (i j : Fin (N + 1))
    (hi : v i ≠ 0) (hj : w j ≠ 0) (h : chartProjPoint N v i hi = chartProjPoint N w j hj) :
    ∃ c : ℂ, w = c • v := by
  have hl (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) : ℓ v = 0 ↔ ℓ w = 0 := by
    have h1 := chartPoint_linearForm_mem_iff N i (coordinateChartMap N v i hi) ℓ
    have h2 := chartPoint_linearForm_mem_iff N j (coordinateChartMap N w j hj) ℓ
    have hleft : chartPoint N i (coordinateChartMap N v i hi) =
        chartPoint N j (coordinateChartMap N w j hj) :=
      congrArg (fun p => p.left) h
    rw [hleft, h2, chartCoordinates_coordinateChartMap, chartCoordinates_coordinateChartMap,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero] at h1
    simpa [hi, hj] using h1.symm
  by_contra hne
  push Not at hne
  have hw : w ∉ Submodule.span ℂ {v} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, rfl⟩
    exact hne c rfl
  obtain ⟨f, hfw, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hfv : f v = 0 := by
    have : f v ∈ (Submodule.span ℂ {v}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
    rwa [hf, Submodule.mem_bot] at this
  exact hfw ((hl f).mp hfv)

/-- The `j`-th chart point of `u`, included into projective space, is the point with homogeneous
coordinates `u` after replacing `u j` by `1`. -/
theorem chartPointOf_comp_chartInclusion (j : Fin (N + 1)) (u : Fin (N + 1) → ℂ) :
    chartPointOf N j u ≫ chartInclusion N j =
      chartProjPoint N (Function.update u j 1) j (by simp) := by
  apply Over.OverMorphism.ext
  change (chartPointOf N j u).left ≫ Proj.awayι _ _ _ _ =
    Spec.map (CommRingCat.ofHom (chartMap N j u).toRingHom) ≫ Proj.awayι _ _ _ _
  congr 1

/-- The complex point of projective space with homogeneous coordinates `v`, for `v ≠ 0`
(with an arbitrary value at `v = 0`). -/
def projPoint (v : Fin (N + 1) → ℂ) : RationalPoint ℂ (projectiveOver N) :=
  if h : ∃ j, v j ≠ 0 then chartProjPoint N v h.choose h.choose_spec
  else chartProjPoint N (fun _ => 1) 0 one_ne_zero

theorem projPoint_eq (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) (hj : v j ≠ 0) :
    projPoint N v = chartProjPoint N v j hj := by
  have h : ∃ j, v j ≠ 0 := ⟨j, hj⟩
  rw [projPoint, dite_eq_left h]
  exact chartProjPoint_eq N v _ _ _ _

theorem exists_ne_zero_of_ne_zero {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) : ∃ j, v j ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

/-- For nonzero vectors, `projPoint` identifies exactly the proportional ones. -/
theorem projPoint_eq_projPoint_iff {v w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projPoint N v = projPoint N w ↔ ∃ c : ℂ, w = c • v := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero N hv
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne_zero N hw
  rw [projPoint_eq N v i hi, projPoint_eq N w j hj]
  refine ⟨exists_smul_eq_of_chartProjPoint_eq N v w i j hi hj, ?_⟩
  rintro ⟨c, rfl⟩
  rw [chartProjPoint_eq N (c • v) j i hj (by
    have hc : c ≠ 0 := by rintro rfl; simp at hj
    simp [hc, hi])]
  exact (chartProjPoint_smul N v c i _ hi).symm

/-- Near a vector with `v j ≠ 0`, `projPoint` factors through the `j`-th chart. -/
theorem projPoint_eq_chartInclusion (v : Fin (N + 1) → ℂ) (j : Fin (N + 1)) (hj : v j ≠ 0) :
    projPoint N v = chartPointOf N j ((v j)⁻¹ • v) ≫ chartInclusion N j := by
  have hupd : Function.update ((v j)⁻¹ • v) j 1 = (v j)⁻¹ • v := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hj]
    · simp [Function.update_of_ne hk]
  rw [chartPointOf_comp_chartInclusion, projPoint_eq N v j hj]
  have h1 : (Function.update ((v j)⁻¹ • v) j 1) j ≠ 0 := by simp
  have h2 : ((v j)⁻¹ • v) j ≠ 0 := by simp [hj]
  calc chartProjPoint N v j hj = chartProjPoint N ((v j)⁻¹ • v) j h2 :=
        (chartProjPoint_smul N v _ j h2 hj).symm
    _ = chartProjPoint N (Function.update ((v j)⁻¹ • v) j 1) j h1 := by
        congr 1
        exact hupd.symm

section Analytic

open Filter Topology

variable {N} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map into homogeneous coordinates that is analytic at `z₀` and does not vanish there
induces a map into the complex points of projective space that is analytic at `z₀`. -/
theorem contMDiffAt_projPoint_comp {g : E → Fin (N + 1) → ℂ} {z₀ : E}
    (hg : ContDiffAt ℂ ω g z₀) (hz₀ : g z₀ ≠ 0) :
    letI := smoothSchemePointCharts (X := projectiveOver N)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ω (fun z => projPoint N (g z)) z₀ := by
  let := smoothSchemePointCharts (X := projectiveOver N)
    (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne_zero N hz₀
  let := smoothSchemePointCharts (smooth_chartScheme N j)
  have hgj : ContDiffAt ℂ ω (fun z => g z j) z₀ := contDiffAt_pi.mp hg j
  have hev : ∀ᶠ z in 𝓝 z₀, g z j ≠ 0 := hgj.continuousAt.eventually_ne hj
  have hh : ContDiffAt ℂ ω (fun z => (g z j)⁻¹ • g z) z₀ := (hgj.inv hj).smul hg
  have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ω
      (fun z => chartPointOf N j ((g z j)⁻¹ • g z) ≫ chartInclusion N j) z₀ :=
    (contMDiff_rationalSchemePointsMap (smooth_chartScheme N j)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
      (chartInclusion N j)).contMDiffAt.comp z₀
      ((contMDiff_chartPointOf N j).contMDiffAt.comp z₀ hh.contMDiffAt)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  exact projPoint_eq_chartInclusion N (g z) j hz

/-- If the differential at `z₀` of `z ↦ projPoint (g z)` kills `v`, then the derivative of `g`
at `z₀` sends `v` into the line spanned by `g z₀`. -/
theorem exists_fderiv_eq_smul_of_mfderiv_projPoint_comp {g : E → Fin (N + 1) → ℂ} {z₀ : E}
    (hg : ContDiffAt ℂ ω g z₀) (hz₀ : g z₀ ≠ 0) :
    letI := smoothSchemePointCharts (X := projectiveOver N)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
    ∀ v : E, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) (fun z => projPoint N (g z)) z₀ v = 0 →
      ∃ c : ℂ, fderiv ℂ g z₀ v = c • g z₀ := by
  let := smoothSchemePointCharts (X := projectiveOver N)
    (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
  intro v hv
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne_zero N hz₀
  let := smoothSchemePointCharts (smooth_chartScheme N j)
  have hgj : ContDiffAt ℂ ω (fun z => g z j) z₀ := contDiffAt_pi.mp hg j
  have hev : ∀ᶠ z in 𝓝 z₀, g z j ≠ 0 := hgj.continuousAt.eventually_ne hj
  set h : E → Fin (N + 1) → ℂ := fun z => (g z j)⁻¹ • g z with h_def
  have hh : ContDiffAt ℂ ω h z₀ := (hgj.inv hj).smul hg
  set P : E → RationalPoint ℂ (chartScheme N j) := fun z => chartPointOf N j (h z) with P_def
  have hP : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) P z₀ :=
    ((contMDiff_chartPointOf N j).contMDiffAt.comp z₀ hh.contMDiffAt).mdifferentiableAt
      (by simp)
  set ι : RationalPoint ℂ (chartScheme N j) → RationalPoint ℂ (projectiveOver N) :=
    fun p => p ≫ chartInclusion N j with ι_def
  have hι : IsLocalDiffeomorph 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ω ι :=
    isLocalDiffeomorph_rationalSchemePointsMap (smooth_chartScheme N j)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N) (chartInclusion N j)
      (etale_chartInclusion N j)
  have heq : (fun z => projPoint N (g z)) =ᶠ[𝓝 z₀] ι ∘ P := by
    filter_upwards [hev] with z hz
    exact projPoint_eq_chartInclusion N (g z) j hz
  have hPv : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) P z₀ v = 0 := by
    have h1 : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) (ι ∘ P) z₀ v = 0 := by
      rw [heq.mfderiv_eq] at hv
      exact hv
    rw [mfderiv_comp z₀ ((hι (P z₀)).mdifferentiableAt (by simp)) hP] at h1
    have h2 : mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ι (P z₀)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) P z₀ v) = 0 := h1
    obtain ⟨e, he⟩ := (hι (P z₀)).isInvertible_mfderiv (by simp)
    have h3 : (e : TangentSpace 𝓘(ℂ, Fin N → ℂ) (P z₀) →L[ℂ]
        TangentSpace 𝓘(ℂ, Fin N → ℂ) (ι (P z₀))) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) P z₀ v) =
          0 := by
      rw [he]
      exact h2
    exact (map_eq_zero_iff e e.injective).mp h3
  have hk (k : Fin (N + 1)) : fderiv ℂ (fun z => h z k) z₀ v = 0 := by
    by_cases hkj : k = j
    · subst hkj
      have hc : (fun z => h z k) =ᶠ[𝓝 z₀] fun _ => (1 : ℂ) := by
        filter_upwards [hev] with z hz
        simp [h_def, hz]
      rw [hc.fderiv_eq, fderiv_const_apply]
      rfl
    · have hcd : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ)
          (chartEval N j (chartRatio N j k)) (P z₀) :=
        (contMDiff_chartEval N j (chartRatio N j k)).contMDiffAt.mdifferentiableAt (by simp)
      have hfun : (fun z => h z k) = chartEval N j (chartRatio N j k) ∘ P := by
        funext z
        exact (congrFun (chartEval_comp_chartPointOf N j k hkj) (h z)).symm
      have hmf : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (chartEval N j (chartRatio N j k) ∘ P) z₀ v = 0 := by
        rw [mfderiv_comp z₀ hcd hP]
        exact (congrArg (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ) (chartEval N j (chartRatio N j k))
          (P z₀)) hPv).trans (map_zero _)
      rw [← hfun, mfderiv_eq_fderiv] at hmf
      exact hmf
  have hhv : fderiv ℂ h z₀ v = 0 := by
    funext k
    have := fderiv_apply (hh.differentiableAt (by simp)) k
    rw [Pi.zero_apply, ← hk k, this]
    rfl
  refine ⟨fderiv ℂ (fun z => g z j) z₀ v * (g z₀ j)⁻¹, ?_⟩
  have hgeq : g =ᶠ[𝓝 z₀] (fun z => g z j) • h := by
    filter_upwards [hev] with z hz
    simp [h_def, smul_smul, hz]
  rw [hgeq.fderiv_eq, fderiv_smul (hgj.differentiableAt (by simp))
    (hh.differentiableAt (by simp)), add_apply,
    smul_apply, hhv, smul_zero, zero_add,
    ContinuousLinearMap.smulRight_apply, h_def, mul_smul]

end Analytic

end Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints

import Langlands.Representation.Archimedean.AdjointSliceDistributionDescent

/-! # Infinitesimal invariance on an adjoint slice -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section Chart

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A field whose pushforward is a smooth linear combination of infinitesimal
ambient symmetries annihilates the normalized chart distribution. -/
theorem eval_chartDistribution_eq_zero_of_liftedLinearField
    {e : OpenPartialHomeomorph F E} {U : Opens F} {A : Opens E}
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (L : F ≃L[ℝ] E) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)
    {ρ : E →L[ℝ] E →L[ℝ] E} {D : 𝓓'(A, ℂ)} (hD : IsInvariantUnderLinearFields ρ D)
    {V : F → F} (hV : ContDiffOn ℝ ∞ V U) {c : F → E} (hc : ContDiffOn ℝ ∞ c U)
    (hd : ∀ p ∈ U, fderiv ℝ e p (V p) = ρ (c p) (e p)) (f : 𝓓(U, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hei L hU hA D (vectorFieldDivergenceTest hV f) = 0 := by
  let b := Module.finBasis ℝ E
  let Y (j : Fin (Module.finrank ℝ E)) := chartVectorField e (ρ (b j))
  let β (j : Fin (Module.finrank ℝ E)) (p : F) := b.coord j (c p)
  let T := jacobianNormalizedOpenChartDistribution he hei L hU hA D
  have hY (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (Y j) U :=
    (contDiffOn_chartVectorField he hei (ρ (b j)).contDiff.contDiffOn).mono hU
  have hβ (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (β j) U :=
    (b.coord j).toContinuousLinearMap.contDiff.comp_contDiffOn hc
  have hT (j : Fin (Module.finrank ℝ E)) (g : 𝓓(U, ℝ)) :
      T (vectorFieldDivergenceTest (hY j) g) = 0 := by
    have h := DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hei L hU hA D
        (ρ (b j)).contDiff) g
    rw [hD (b j)] at h
    exact h
  have hsum (p : F) (hp : p ∈ U) : V p = ∑ j, β j p • Y j p := by
    let M := (ContinuousLinearMap.apply ℝ E (e p)).comp ρ
    have h := fderiv_chart_symm_apply_fderiv he hei (hU hp) (V p)
    rw [hd p hp] at h
    have hb : ∑ j, β j p • b j = c p := b.sum_repr _
    change fderiv ℝ e.symm (e p) (M (c p)) = V p at h
    rw [← hb, map_sum, map_sum] at h
    simpa only [map_smul, M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Y, chartVectorField] using h.symm
  exact eval_vectorFieldDivergenceTest_eq_zero_of_weighted hY hβ hV hsum T hT f

end Chart

section Product

variable {O Z : Type*}
  [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {Q : Opens O} {V : Opens Z} {d : ℕ} {l r : ℝ}

/-- The lift of a linear field on the slice with zero orbit component. -/
def verticalLinearField (O : Type*) [NormedAddCommGroup O] [NormedSpace ℝ O]
    (B : Z →L[ℝ] Z) : O × Z →L[ℝ] O × Z :=
  (0 : O →L[ℝ] O).prodMap B

private theorem vectorFieldDivergence_verticalLinear (B : Z →L[ℝ] Z) (p : O × Z) :
    vectorFieldDivergence (verticalLinearField O B) p = vectorFieldDivergence B p.2 := by
  rw [vectorFieldDivergence, verticalLinearField, ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_prodMap,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.trace_prodMap',
    map_zero, zero_add, vectorFieldDivergence, ContinuousLinearMap.fderiv]

/-- A distribution obtained by factoring through orbit integration inherits
invariance under linear fields acting solely in the second coordinate. -/
theorem eval_sliceFactor_linearField_eq_zero
    (k : (Fin d → ℝ) ≃L[ℝ] O) (hlr : l < r)
    {J : 𝓓(productTestDomain V (openIntervalBox d l r), ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ)}
    (hJ : ∀ f z t, J f (k t, z) = f (z, t))
    {T : 𝓓'(productTestDomain Q V, ℂ)} {S : 𝓓'(V, ℂ)}
    (hS : ∀ f, T (J f) = S (productFiberIntegralTest volume f)) (B : Z →L[ℝ] Z)
    (hT : ∀ f, T (vectorFieldDivergenceTest (verticalLinearField O B).contDiff.contDiffOn f) = 0)
    (f : 𝓓(V, ℝ)) : S (vectorFieldDivergenceTest B.contDiff.contDiffOn f) = 0 := by
  have hmid : (fun _ : Fin d ↦ (l + r) / 2) ∈ openIntervalBox d l r := by
    apply mem_openIntervalBox.mpr
    intro i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hmid
  let R : 𝓓(V, ℝ) →L[ℝ] 𝓓(productTestDomain V (openIntervalBox d l r), ℝ) :=
    productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)
  have hR (g : 𝓓(V, ℝ)) : productFiberIntegralTest volume (R g) = g := by
    ext z
    change (∫ t, χ t * g z) = g z
    rw [integral_mul_const, hχ, one_mul]
  have hJR (g : 𝓓(V, ℝ)) (p : O × Z) : J (R g) p = χ (k.symm p.1) * g p.2 := by
    have h := hJ (R g) p.2 (k.symm p.1)
    rwa [k.apply_symm_apply] at h
  let B' := verticalLinearField O B
  have hintertwine : vectorFieldDivergenceTest (Ω := productTestDomain Q V)
      B'.contDiff.contDiffOn (J (R f)) =
      J (R (vectorFieldDivergenceTest B.contDiff.contDiffOn f)) := by
    ext p
    rw [vectorFieldDivergenceTest_apply, hJR, hJR, vectorFieldDivergenceTest_apply,
      vectorFieldDivergence_verticalLinear]
    let P := (k.symm : O →L[ℝ] (Fin d → ℝ)).comp (ContinuousLinearMap.fst ℝ O Z)
    let Q' := ContinuousLinearMap.snd ℝ O Z
    have hχp := ((χ.contDiff.differentiable (by simp) (P p)).hasFDerivAt.comp p P.hasFDerivAt)
    have hfp := ((f.contDiff.differentiable (by simp) (Q' p)).hasFDerivAt.comp p Q'.hasFDerivAt)
    have hd := hχp.mul hfp
    change HasFDerivAt (fun x : O × Z ↦ χ (k.symm x.1) * f x.2) _ p at hd
    rw [funext (hJR f), hd.fderiv]
    have hP : P (B' p) = 0 := k.symm.map_zero
    have hQ' : Q' (B' p) = B p.2 := rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      hP, hQ', map_zero, mul_zero, add_zero]
    change -(χ (k.symm p.1) * fderiv ℝ f p.2 (B p.2) +
      χ (k.symm p.1) * f p.2 * vectorFieldDivergence B p.2) = _
    ring
  have hz := hT (J (R f))
  change T (vectorFieldDivergenceTest B'.contDiff.contDiffOn (J (R f))) = 0 at hz
  rwa [hintertwine, hS, hR] at hz

end Product

section AffineSlice

variable {E O Z X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {e : OpenPartialHomeomorph (O × Z) E}
  {Q : Opens O} {V : Opens Z} {A : Opens E}
  {d : ℕ} {l r : ℝ}

/-- In a chart given by a smooth family of bracket-preserving maps applied to an
affine slice, the slice distribution inherits the infinitesimal symmetries that
are tangent to the affine slice and act linearly in its coordinates. -/
theorem isInvariantUnderLinearFields_affineAdjointSliceFactor
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (L : (O × Z) ≃L[ℝ] E) (hU : productTestDomain Q V ≤ chartSource e) (hA : e.target ⊆ A)
    {ρ : E →L[ℝ] E →L[ℝ] E} {D : 𝓓'(A, ℂ)} (hD : IsInvariantUnderLinearFields ρ D)
    {C : O → E →L[ℝ] E} (hC : ContDiff ℝ ∞ C)
    (hCρ : ∀ (o : O) (u v : E), C o (ρ u v) = ρ (C o u) (C o v))
    {x : E} {j : Z →L[ℝ] E}
    (heq : EqOn e (fun p ↦ C p.1 (x + j p.2)) e.source)
    {τ : X → E} {η : X → Z →L[ℝ] Z}
    (hη : ∀ y w, j (η y w) = ρ (τ y) (x + j w))
    (k : (Fin d → ℝ) ≃L[ℝ] O) (hlr : l < r)
    {J : 𝓓(productTestDomain V (openIntervalBox d l r), ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ)}
    (hJ : ∀ f z t, J f (k t, z) = f (z, t)) {S : 𝓓'(V, ℂ)}
    (hS : ∀ f, jacobianNormalizedOpenChartDistribution he hei L hU hA D (J f) =
      S (productFiberIntegralTest volume f)) : IsInvariantUnderLinearFields η S := by
  intro y
  apply DFunLike.ext
  intro f
  refine eval_sliceFactor_linearField_eq_zero k hlr hJ hS (η y) (fun g ↦ ?_) f
  let B := verticalLinearField O (η y)
  let c (p : O × Z) := C p.1 (τ y)
  have hc : ContDiff ℝ ∞ c := (hC.comp contDiff_fst).clm_apply contDiff_const
  refine eval_chartDistribution_eq_zero_of_liftedLinearField he hei L hU hA hD
    B.contDiff.contDiffOn hc.contDiffOn (fun p hp ↦ ?_) g
  let i (w : Z) := (p.1, w)
  let i' := ContinuousLinearMap.inr ℝ O Z
  have hi : HasFDerivAt i i' p.2 := by
    exact ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) p.2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hp' : p ∈ e.source := hU hp
  have hd : HasFDerivAt e (fderiv ℝ e p) (i p.2) :=
    ((he.contDiffAt (e.open_source.mem_nhds hp')).differentiableAt (by simp)).hasFDerivAt
  have hslice : HasFDerivAt (fun w : Z ↦ C p.1 (x + j w)) ((C p.1).comp j) p.2 :=
    (C p.1).hasFDerivAt.comp p.2 (j.hasFDerivAt.const_add x)
  have hloc : (e : O × Z → E) ∘ i =ᶠ[nhds p.2] fun w ↦ C p.1 (x + j w) := by
    filter_upwards [hi.continuousAt.eventually (e.open_source.mem_nhds hp')] with w hw
    exact heq hw
  have hv := DFunLike.congr_fun ((hd.comp p.2 hi).unique (hslice.congr_of_eventuallyEq hloc)) (η y p.2)
  change fderiv ℝ e p (B p) = C p.1 (j (η y p.2)) at hv
  rw [hv, hη, hCρ, heq hp']

end AffineSlice

end Langlands.Archimedean

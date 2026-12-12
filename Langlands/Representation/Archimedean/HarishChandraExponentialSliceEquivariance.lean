import Langlands.Representation.Archimedean.HarishChandraExponentialSliceDensity

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

omit [I.Boundaryless] [T2Space G] in
/-- Transport a group adjoint action to the product of the transverse and
    fixed spaces of the split base point. -/
def exponentialSliceAdjointCoordinates (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (g : G) :
    Params(a) →L[ℝ] Params(a) :=
  let M := fixedExponentialSliceBlockEquiv I a ha
  let A : E →L[ℝ] E := groupTangentConjugation I g
  M.symm.toContinuousLinearMap.comp (A.comp M.toContinuousLinearMap)

omit [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] in
private theorem commute_groupTangentConjugation {g a : G} (h : Commute g a) :
    Commute (groupTangentConjugation I g : E →L[ℝ] E) (groupTangentConjugation I a : E →L[ℝ] E) := by
  change (groupTangentConjugation I g : E →L[ℝ] E).comp (groupTangentConjugation I a) =
    (groupTangentConjugation I a : E →L[ℝ] E).comp (groupTangentConjugation I g)
  rw [← groupTangentConjugation_mul, ← groupTangentConjugation_mul, h.eq]

omit [I.Boundaryless] [T2Space G] in
private theorem adjoint_mem_fixed {g a : G} (h : Commute g a) (v : Fixed(a)) :
    (groupTangentConjugation I g : E →L[ℝ] E) v.val ∈ Fixed(a) := by
  let A : E →L[ℝ] E := groupTangentConjugation I a
  let K : E →L[ℝ] E := groupTangentConjugation I g
  have hv : A v.val = v.val := by
    have hv := v.property
    change A v.val - v.val = 0 at hv
    exact sub_eq_zero.mp hv
  have hk := DFunLike.congr_fun (commute_groupTangentConjugation I h).eq v.val
  change K (A v.val) = A (K v.val) at hk
  change A (K v.val) - K v.val = 0
  rw [← hk, hv, sub_self]

omit [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] in
private theorem adjoint_mem_orbit {g a : G} (h : Commute g a) (v : Orbit(a)) :
    (groupTangentConjugation I g : E →L[ℝ] E) v.val ∈ Orbit(a) := by
  let A : E →L[ℝ] E := groupTangentConjugation I a⁻¹
  let K : E →L[ℝ] E := groupTangentConjugation I g
  obtain ⟨w, hw⟩ := v.property
  change A w - w = v.val at hw
  have hk := DFunLike.congr_fun (commute_groupTangentConjugation I h.inv_right).eq w
  change K (A w) = A (K w) at hk
  refine ⟨K w, ?_⟩
  change A (K w) - K w = K v.val
  rw [← hw, map_sub, hk]

omit [I.Boundaryless] [T2Space G] in
theorem exponentialSliceAdjointCoordinates_components (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) {g : G}
    (hg : Commute g a) (p : Params(a)) :
    let K : E →L[ℝ] E := groupTangentConjugation I g
    let q := exponentialSliceAdjointCoordinates I a ha g p
    q.1.val = K p.1.val ∧ q.2.val = K p.2.val := by
  intro K q
  let M := fixedExponentialSliceBlockEquiv I a ha
  let x : Orbit(a) := ⟨K p.1.val, adjoint_mem_orbit I hg p.1⟩
  let y : Fixed(a) := ⟨K p.2.val, adjoint_mem_fixed I hg p.2⟩
  have hq : q = (x, y) := by
    apply M.injective
    change M (M.symm (K (M p))) = M (x, y)
    rw [M.apply_symm_apply]
    change K (p.1.val + p.2.val) = K p.1.val + K p.2.val
    exact map_add K _ _
  rw [hq]
  exact ⟨rfl, rfl⟩

/-- Conjugation by a group element commuting with the base point acts
    on the whole exponential chart by its two adjoint components. -/
theorem fixedExponentialConjugationSlice_adjointCoordinates (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) {g : G}
    (hg : Commute g a) (p : Params(a)) :
    fixedExponentialConjugationSlice I a (exponentialSliceAdjointCoordinates I a ha g p) =
      g * fixedExponentialConjugationSlice I a p * g⁻¹ := by
  let K : E →L[ℝ] E := groupTangentConjugation I g
  let e := boundarylessExponential (G := G) I
  let C (u : G) := g * u * g⁻¹
  let q := exponentialSliceAdjointCoordinates I a ha g p
  obtain ⟨h₁, h₂⟩ := exponentialSliceAdjointCoordinates_components I a ha hg p
  have h₁' : q.1.val = K p.1.val := h₁
  have h₂' : q.2.val = K p.2.val := h₂
  have hC (u : E) : e (K u) = C (e u) := (conjugation_boundarylessExponential I g u).symm
  have hm (u v : G) : C (u * v) = C u * C v := by
    change g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹)
    group
  have hi (u : G) : C u⁻¹ = (C u)⁻¹ := by
    change g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹
    group
  have hCa : C a = a := mul_inv_eq_iff_eq_mul.mpr hg.eq
  change e q.1.val * (a * e q.2.val) * (e q.1.val)⁻¹ =
    C (e p.1.val * (a * e p.2.val) * (e p.1.val)⁻¹)
  rw [h₁', h₂', hC, hC, hm, hm, hm, hi, hCa]

/-- The chart density is invariant under the coordinate action of an
    element commuting with the base point. -/
theorem fixedExponentialSliceDensity_adjointCoordinates
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (L : Params(a) ≃L[ℝ] E) {g : G} (hg : Commute g a) (p : Params(a)) :
    fixedExponentialSliceDensity I a L (exponentialSliceAdjointCoordinates I a ha g p) =
      fixedExponentialSliceDensity I a L p := by
  let φ := fixedExponentialConjugationSlice I a
  let N := exponentialSliceAdjointCoordinates I a ha g
  let K : E →L[ℝ] E := groupTangentConjugation I g
  let M := fixedExponentialSliceBlockEquiv I a ha
  have hdet : N.det = K.det := LinearMap.det_conj K.toLinearMap M.symm.toLinearEquiv
  have hN : |N.det| = 1 := hdet ▸ absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass g
  have hφ := (contMDiff_fixedExponentialConjugationSlice I a).mdifferentiable (by simp)
  have heq : φ ∘ N = fun q => g * φ q * g⁻¹ :=
    funext (fixedExponentialConjugationSlice_adjointCoordinates I a ha hg)
  have hd := rightCoordinateDensity_comp I L (hφ (N p)) N.differentiableAt
  rw [heq, rightCoordinateDensity_conjugation I L (hφ p) g, N.fderiv, hN,
    absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass, one_mul, mul_one] at hd
  exact hd.symm

end Langlands.Archimedean

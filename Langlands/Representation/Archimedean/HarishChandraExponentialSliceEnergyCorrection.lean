import Langlands.Representation.Archimedean.HarishChandraExponentialSliceSymbolLift

noncomputable section

open Function MeasureTheory NormedSpace Set
open scoped ContDiff Interval Manifold

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

/-- Opposite arguments of the first exponential difference factor give
    adjoint operators for the invariant form. -/
theorem harishChandraInvariantForm_expDifferenceFactor_neg (hclass : IsHarishChandraClass (G := G) I)
    (Z x y : 𝔤) :
    let T : E →L[ℝ] E := continuousLieAdjoint (G := G) I Z
    harishChandraInvariantForm I hclass (expDifferenceFactor (-T) x) y =
      harishChandraInvariantForm I hclass x (expDifferenceFactor T y) := by
  intro T
  let B : LinearMap.BilinForm ℝ E := harishChandraInvariantForm I hclass
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := B.toContinuousBilinearMap
  let x₀ : E := x
  let y₀ : E := y
  let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ y₀).comp (Bc.comp (ContinuousLinearMap.apply ℝ E x₀))
  let R : (E →L[ℝ] E) →L[ℝ] ℝ := (Bc x₀).comp (ContinuousLinearMap.apply ℝ E y₀)
  let u (t : ℝ) := exp (t • (-T))
  let v (t : ℝ) := exp (t • T)
  let γ (t : ℝ) := boundarylessOneParameterSubgroup Z (Multiplicative.ofAdd t)
  have hγ (t : ℝ) : γ (-t) = (γ t)⁻¹ :=
    map_inv (boundarylessOneParameterSubgroup Z) (Multiplicative.ofAdd t)
  have hAd (t : ℝ) : (groupTangentConjugation I (γ t) : E →L[ℝ] E) = v t :=
    groupTangentConjugation_boundarylessOneParameterSubgroup I Z t
  have hu (t : ℝ) : u t = v (-t) := by simp only [u, v, smul_neg, neg_smul]
  have heq : (fun t => L (u t)) = fun t => R (v t) := by
    funext t
    change B (u t x₀) y₀ = B x₀ (v t y₀)
    rw [hu t, ← hAd (-t), ← hAd t, hγ t]
    have h := harishChandraInvariantForm_apply_adjoint I hclass (γ t)
      ((groupTangentConjugation I (γ t)⁻¹) x) y
    rw [groupTangentConjugation_apply_inv I (γ t) x] at h
    exact h.symm
  have he : Continuous (exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    continuous_iff_continuousAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).continuousAt
  have huv (S : E →L[ℝ] E) : Continuous (fun t : ℝ => exp (t • S)) :=
    he.comp (continuous_id.smul continuous_const)
  change L (∫ t in (0 : ℝ)..1, u t) = R (∫ t in (0 : ℝ)..1, v t)
  rw [← L.intervalIntegral_comp_comm ((huv (-T)).intervalIntegrable _ _),
    ← R.intervalIntegral_comp_comm ((huv T).intervalIntegrable _ _), heq]

/-- The infinitesimal conjugation parameter correcting one real component of
    the ambient form representative along the translated exponential. -/
def exponentialSliceEnergyLift (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (Y : Fixed(a))
    (c : ℂ →ₗ[ℝ] ℝ) (l : 𝔤 →ₗ[ℝ] ℂ) : E :=
  let r : 𝔤 := covectorRepresenter (harishChandraInvariantForm I hclass)
    (harishChandraInvariantForm_nondegenerate I hclass) c l
  exponentialSliceSymbolLift (E := E) I a ha Y r

set_option maxHeartbeats 1000000 in
/-- On the split exponential slice, the difference between ambient and slice
    energies of arbitrary covectors factors through infinitesimal conjugation. -/
theorem exists_exponentialSliceEnergyLift (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∃ V : Set Fixed(a), IsOpen V ∧ 0 ∈ V ∧ ContDiffOn ℝ ∞ (exponentialSliceSymbolLift I a ha) V ∧
      ∀ Y ∈ V, ∀ (l m : 𝔤 →ₗ[ℝ] ℂ),
        let J : realAdjointFixedSubalgebra I a →ₗ[ℝ] 𝔤 :=
          (Fixed(a)).subtype.comp (fixedExponentialDerivative I a Y).toLinearMap
        let D := exponentialSliceConjugationOperator I a Y
        inverseFormCovectorPairing (harishChandraInvariantForm I hclass)
          (harishChandraInvariantForm_nondegenerate I hclass) l m =
        inverseFormCovectorPairing (harishChandraFixedInvariantForm I hclass a)
          (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) (l.comp J) (m.comp J) +
        (m (D (exponentialSliceEnergyLift I hclass a ha Y Complex.reLm l)) +
          Complex.I * m (D (exponentialSliceEnergyLift I hclass a ha Y Complex.imLm l))) := by
  obtain ⟨V, hVo, hV₀, hVd, hV⟩ := exists_exponentialSliceSymbolLift I a ha
  refine ⟨V, hVo, hV₀, hVd, ?_⟩
  intro Y hY l m J D
  let B := harishChandraInvariantForm I hclass
  let hB := harishChandraInvariantForm_nondegenerate I hclass
  let BF := harishChandraFixedInvariantForm I hclass a
  let hBF := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  let M := fixedExponentialSliceBlockEquiv I a ha
  let T (Z : Fixed(a)) : E →L[ℝ] E := continuousLieAdjoint (G := G) I Z.val
  let T₀ := T Y
  let P := expDifferenceFactor T₀
  let Q := expDifferenceFactor (-T₀)
  let Pplus := fixedExponentialDerivative I a Y
  let Pminus := fixedExponentialDerivative I a (-Y)
  have hneg (z : Fixed(a)) : (Pminus z).val = Q z.val := by
    change expDifferenceFactor (T (-Y)) z.val = expDifferenceFactor (-T Y) z.val
    have h : T (-Y) = -T Y := by
      change continuousLieAdjoint (G := G) I ((-Y).val) = -continuousLieAdjoint (G := G) I Y.val
      rw [Submodule.coe_neg, map_neg]
    rw [h]
  have hcomp (c : ℂ →ₗ[ℝ] ℝ) :
      m (covectorRepresenter B hB c l) =
        (m.comp J) (covectorRepresenter BF hBF c (l.comp J)) +
          m (D (exponentialSliceEnergyLift I hclass a ha Y c l)) := by
    let r := covectorRepresenter B hB c l
    let rF := covectorRepresenter BF hBF c (l.comp J)
    let u := (M.symm r).1
    let w := (M.symm r).2
    let u₀ : 𝔤 := u.val
    let w₀ : 𝔤 := w.val
    let wF : realAdjointFixedSubalgebra I a := Pminus w
    let rP : 𝔤 := P (Q w.val)
    have hr : u₀ + w₀ = r := M.apply_symm_apply r
    have hF : rF = wF := by
      apply sub_eq_zero.mp
      apply hBF.1
      intro z
      let Z : 𝔤 := Y.val
      let z₀ : 𝔤 := z.val
      let j : 𝔤 := (Pplus z).val
      have horth : B u₀ j = 0 := by
        rw [(harishChandraInvariantForm_isSymm I hclass).eq u₀ j]
        exact harishChandraInvariantForm_fixed_orbit I hclass a (Pplus z) u.property
      have hBf : BF wF z = c (l (J z)) := calc
        _ = B (Q w₀) z₀ := congrArg (fun q : 𝔤 => B q z₀) (hneg w)
        _ = B w₀ j := harishChandraInvariantForm_expDifferenceFactor_neg I hclass Z w₀ z₀
        _ = B r j := by rw [← hr, map_add, LinearMap.add_apply, horth, zero_add]
        _ = _ := bilinForm_covectorRepresenter B hB c l j
      rw [map_sub, LinearMap.sub_apply, bilinForm_covectorRepresenter, hBf]
      exact sub_self _
    have hLift := hV Y hY r
    change D (exponentialSliceEnergyLift I hclass a ha Y c l) = r - rP at hLift
    have hPr : J rF = rP := by
      rw [hF]
      change P (Pminus w).val = P (Q w.val)
      rw [hneg]
    change m r = m (J rF) + m (D (exponentialSliceEnergyLift I hclass a ha Y c l))
    rw [hPr, hLift, map_sub]
    abel
  unfold inverseFormCovectorPairing
  change m (covectorRepresenter B hB _ l) + Complex.I * m (covectorRepresenter B hB _ l) = _
  rw [hcomp Complex.reLm, hcomp Complex.imLm]
  ring

end Langlands.Archimedean

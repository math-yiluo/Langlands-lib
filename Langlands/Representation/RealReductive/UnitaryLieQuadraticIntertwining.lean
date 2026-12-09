import Langlands.Representation.RealReductive.UnitaryLieTraceContraction
import Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quadratic intertwining for a weighted Lie orbital integral

Covariance of the negative-trace contraction allows the quadratic differential
operator to pass under the orbital integral on the regular diagonal.
-/

open Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- Every ambient derivative of the test pullback at a regular diagonal
is Bochner integrable as a function of the conjugator. -/
theorem integrable_iteratedFDeriv_unitaryLieMatrixConjugation
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (d : ι → Fin n → ℂ) (hd : ∀ i, Injective (d i)) (j : ℕ) :
    Integrable (fun g : G => iteratedFDeriv ℝ j (F ∘ unitaryLieMatrixConjugation g)
      (fun i => Matrix.diagonal (d i))) μ := by
  let D : A := fun i => Matrix.diagonal (d i)
  let L : G → A →L[ℝ] A := unitaryLieMatrixConjugation
  let J (g : G) := iteratedFDeriv ℝ j (F ∘ L g) D
  have hL : Continuous L := continuous_unitaryLieMatrixConjugation
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => A) (fun _ : Fin j => A) ℂ
  have hC : Continuous (fun g : G => C (fun _ => L g)) :=
    C.cont.comp (continuous_pi fun _ => hL)
  have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hJ : Continuous J :=
    (hC.clm_apply ((hF.continuous_iteratedFDeriv hj).comp (hL.clm_apply continuous_const))).congr
      fun g => ((L g).iteratedFDeriv_comp_right hF D hj).symm
  obtain ⟨s, hs⟩ := hS.isBounded.exists_norm_le
  obtain ⟨K, hK, hnear⟩ := exists_compact_unitaryLieMatrixConjugators (p := p) d hd s
  refine hJ.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure ?_)
  refine closure_minimal ?_ hK.isClosed
  intro g hg
  by_contra hgK
  have hzero : F ∘ L g =ᶠ[𝓝 D] 0 := hnear.mono fun X hX => by
    change F (L g X) = 0
    by_contra hne
    exact hgK (hX g (hs _ (subset_tsupport _ hne)))
  exact hg <| by
    change J g = 0
    dsimp only [J]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- Applying the trace Laplacian to the orbital average at a regular
diagonal is the same as applying it to the test before averaging. -/
theorem unitaryLieTraceLaplacian_orbitalIntegral
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (d : ι → Fin n → ℂ) (hd : ∀ i, Injective (d i)) :
    let D : A := fun i => Matrix.diagonal (d i)
    unitaryLieTraceLaplacian p (unitaryLieMatrixOrbitGroupIntegral μ F) D =
      unitaryLieMatrixOrbitGroupIntegral μ (unitaryLieTraceLaplacian p F) D := by
  let D : A := fun i => Matrix.diagonal (d i)
  let J (g : G) := iteratedFDeriv ℝ 2 (F ∘ unitaryLieMatrixConjugation g) D
  let I := ∫ g : G, J g ∂μ
  have hJ : Integrable J μ := integrable_iteratedFDeriv_unitaryLieMatrixConjugation μ hF hS d hd 2
  have hderiv : iteratedFDeriv ℝ 2 (unitaryLieMatrixOrbitGroupIntegral μ F) D = I :=
    (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d hd).2 2
  change unitaryLieTraceLaplacian p (unitaryLieMatrixOrbitGroupIntegral μ F) D = _
  calc
    _ = unitaryLieTraceContraction p
        (iteratedFDeriv ℝ 2 (unitaryLieMatrixOrbitGroupIntegral μ F) D) :=
      unitaryLieTraceLaplacian_eq_traceContraction _ _
    _ = unitaryLieTraceContraction p I :=
      congrArg (fun H => unitaryLieTraceContraction p H) hderiv
    _ = ∫ g : G, unitaryLieTraceContraction p (J g) ∂μ := by
      exact (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (φ := J)
        (unitaryLieTraceContraction p) hJ).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all μ fun g => ?_)
      let L := unitaryLieMatrixConjugation g
      have h := L.iteratedFDeriv_comp_right hF D (by norm_num : (2 : ℕ∞ω) ≤ ∞)
      calc
        unitaryLieTraceContraction p (J g) =
            unitaryLieTraceContraction p
              ((iteratedFDeriv ℝ 2 F (L D)).compContinuousLinearMap fun _ => L) :=
          congrArg (fun H => unitaryLieTraceContraction p H) h
        _ = unitaryLieTraceContraction p (iteratedFDeriv ℝ 2 F (L D)) :=
          unitaryLieTraceContraction_conj _ g
        _ = unitaryLieTraceLaplacian p F (L D) :=
          (unitaryLieTraceLaplacian_eq_traceContraction _ _).symm

/-- The quadratic operator preserves smoothness and compact support
of ambient tests. -/
theorem contDiff_hasCompactSupport_unitaryLieTraceLaplacian {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    ContDiff ℝ ∞ (unitaryLieTraceLaplacian p F) ∧
      HasCompactSupport (unitaryLieTraceLaplacian p F) := by
  rw [show unitaryLieTraceLaplacian p F =
    (unitaryLieTraceContraction p) ∘ iteratedFDeriv ℝ 2 F from
      funext (unitaryLieTraceLaplacian_eq_traceContraction F)]
  exact ⟨(unitaryLieTraceContraction p).contDiff.comp (hF.iteratedFDeriv_right (by simp)),
    (hS.iteratedFDeriv 2).comp_left (map_zero (unitaryLieTraceContraction p))⟩

/-- The quadratic negative-trace Laplacian on bundled ambient tests. -/
def unitaryLieTraceLaplacianTest (p : ι → ℕ) (F : 𝓓((⊤ : TopologicalSpace.Opens A), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens A), ℂ) :=
  let h := contDiff_hasCompactSupport_unitaryLieTraceLaplacian (p := p) F.contDiff F.hasCompactSupport
  ⟨unitaryLieTraceLaplacian p F.toFun, h.1, h.2, subset_univ _⟩

/-- The angle Laplacian intertwines the weighted orbital integral
with the quadratic negative-trace operator on ambient tests. -/
theorem unitaryAngleLaplacian_weightedLieOrbital_eq
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) :
    unitaryAngleLaplacian (unitaryWeightedLieOrbital μ F) θ =
      unitaryWeightedLieOrbital μ (unitaryLieTraceLaplacian p F) θ := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have hd (i : ι) : Injective (d i) := fun _ _ he =>
    hθ i (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))
  rw [unitaryAngleLaplacian_weightedLieOrbital μ hF hS θ hθ]
  exact congrArg (unitaryLieVandermonde θ * ·) (unitaryLieTraceLaplacian_orbitalIntegral μ hF hS d hd)

/-- Quadratic intertwining for bundled tests. -/
theorem unitaryAngleLaplacian_weightedLieOrbital_test
    (μ : Measure G) [IsHaarMeasure μ] (F : 𝓓((⊤ : TopologicalSpace.Opens A), ℂ))
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k)) :
    unitaryAngleLaplacian (unitaryWeightedLieOrbital μ F.toFun) θ =
      unitaryWeightedLieOrbital μ (unitaryLieTraceLaplacianTest p F).toFun θ :=
  unitaryAngleLaplacian_weightedLieOrbital_eq μ F.contDiff F.hasCompactSupport θ hθ

end

end Langlands.RealReductive

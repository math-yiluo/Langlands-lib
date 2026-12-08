import Langlands.Representation.Archimedean.ConjugationCoordinateDistribution

/-! # Constant orbit directions in conjugation coordinates -/

noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E O Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The derivative of a group-valued map with its value moved to the identity
by right translation. -/
def rightLogarithmicDerivative (a : O → G) (p v : O) : E :=
  mfderiv 𝓘(ℝ, O) I (fun q ↦ a q * (a p)⁻¹) p v

theorem contDiff_rightLogarithmicDerivative (a : O → G)
    (ha : ContMDiff 𝓘(ℝ, O) I ∞ a) (v : O) :
    ContDiff ℝ ∞ (fun p ↦ rightLogarithmicDerivative I a p v) := by
  let ψ (z : O × O) := a z.2 * (a z.1)⁻¹
  have hψ : ContMDiff 𝓘(ℝ, O × O) I ∞ ψ :=
    (ha.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : O × O → O)).contMDiff).mul
      (ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : O × O → O)).contMDiff).inv
  let c := extChartAt I (1 : G)
  let W := ψ ⁻¹' c.source
  let J := c ∘ ψ
  have hW : IsOpen W := (isOpen_extChartAt_source 1).preimage hψ.continuous
  have hmem (p : O) : (p, p) ∈ W := by
    change a p * (a p)⁻¹ ∈ c.source
    rw [mul_inv_cancel]
    exact mem_extChartAt_source 1
  have hJ : ContDiffOn ℝ ∞ J W := by
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := by
      change ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (1 : G)) (extChartAt I (1 : G)).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (hc.comp hψ.contMDiffOn (fun _ hz ↦ hz)).contDiffOn
  have hdiff : ContDiff ℝ ∞ (fun p : O ↦ fderiv ℝ J (p, p) (0, v)) := by
    have hder : ContDiffOn ℝ ∞ (fderiv ℝ J) W := hJ.fderiv_of_isOpen hW (by simp)
    have h : ContDiffOn ℝ ∞ (fun p : O ↦ fderiv ℝ J (p, p)) univ := hder.comp
      (contDiff_id.prodMk contDiff_id).contDiffOn (fun p _ ↦ hmem p)
    exact contDiffOn_univ.mp (h.clm_apply (contDiffOn_const (c := (0, v))))
  convert hdiff using 1
  funext p
  let B (q : O) := a q * (a p)⁻¹
  have hB0 : B p = 1 := mul_inv_cancel _
  have hB : ContMDiff 𝓘(ℝ, O) I ∞ B := ha.mul contMDiff_const
  have hc : HasMFDerivAt I 𝓘(ℝ, E) c (B p) (ContinuousLinearMap.id ℝ E) := by
    rw [hB0]
    have h := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (1 : G))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hmd := (hc.comp p (hB.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hstep : HasFDerivAt (fun q : O ↦ (p, q)) (ContinuousLinearMap.inr ℝ O O) p :=
    (hasFDerivAt_const p p).prodMk (hasFDerivAt_id p)
  have hj := ((hJ.contDiffAt (hW.mem_nhds (hmem p))).differentiableAt
    (by simp)).hasFDerivAt.comp p hstep
  have hcompare := congrArg (fun L : O →L[ℝ] E ↦ L v) (hj.unique hmd)
  exact hcompare.symm

variable (e : OpenPartialHomeomorph (O × Z) G)
  (hs : ContMDiffOn I 𝓘(ℝ, O × Z) ∞ e.symm e.target)
  (a : O → G) (ha : ContMDiff 𝓘(ℝ, O) I ∞ a) (b : Z → G)
  (hφ : EqOn e (fun z : O × Z ↦ a z.1 * b z.2 * (a z.1)⁻¹) e.source)

include hs ha hφ in
/-- Varying the first parameter of a conjugation chart gives the pulled-back
conjugation field of the right-translated tangent of its conjugator. -/
theorem coordinateConjugationField_rightLogarithmicDerivative {p : O × Z}
    (hp : p ∈ e.source) (v : O) :
    coordinateConjugationField I e (rightLogarithmicDerivative (E := E) I a p.1 v) p = (v, 0) := by
  let B (q : O) := a q * (a p.1)⁻¹
  let C (g : G) := g * e p * g⁻¹
  let L (q : O) := (q, p.2)
  have hB0 : B p.1 = 1 := mul_inv_cancel _
  have hC0 : C (B p.1) = e p := by simp [C, hB0]
  have heq : (e.symm ∘ C ∘ B) =ᶠ[𝓝 p.1] L := by
    have hL : Continuous L := continuous_id.prodMk continuous_const
    filter_upwards [hL.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
    change e.symm (C (B q)) = L q
    have h : C (B q) = e (L q) := by
      simp only [C, B, hφ hp, hφ hq, L]
      group
    rw [h, e.left_inv hq]
  have hB : MDifferentiableAt 𝓘(ℝ, O) I B p.1 :=
    (ha.mul contMDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hC : HasMFDerivAt I I C (B p.1) (mfderiv I I C 1) := by
    rw [hB0]
    have hc : ContMDiff I I ∞ C := (contMDiff_id.mul contMDiff_const).mul contMDiff_id.inv
    exact (hc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hS : HasMFDerivAt I 𝓘(ℝ, O × Z) e.symm (C (B p.1))
      (mfderiv I 𝓘(ℝ, O × Z) e.symm (e p)) := by
    rw [hC0]
    exact ((hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hD := (hS.comp p.1 (hC.comp p.1 hB.hasMFDerivAt)).mfderiv
  have hL : HasFDerivAt L (ContinuousLinearMap.inl ℝ O Z) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h := heq.mfderiv_eq (I := 𝓘(ℝ, O)) (I' := 𝓘(ℝ, O × Z))
  rw [hD, hL.hasMFDerivAt.mfderiv] at h
  exact congrArg (fun T : O →L[ℝ] O × Z ↦ T v) h

variable [FiniteDimensional ℝ E]

include hs ha hφ in
/-- The constant orbit direction is a smooth linear combination of the
pulled-back conjugation fields indexed by a basis of the Lie algebra. -/
theorem exists_smooth_coefficients_coordinateConjugationField (v : O)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    ∃ β : Fin (Module.finrank ℝ E) → O × Z → ℝ,
      (∀ j, ContDiff ℝ ∞ (β j)) ∧
      ∀ p ∈ e.source, (v, (0 : Z)) =
        ∑ j, β j p • coordinateConjugationField I e (basis j) p := by
  let β (j : Fin (Module.finrank ℝ E)) (p : O × Z) :=
    basis.equivFun (rightLogarithmicDerivative I a p.1 v) j
  refine ⟨β, fun j ↦ ?_, fun p hp ↦ ?_⟩
  · let Q := basis.equivFun.toContinuousLinearEquiv
    exact (contDiff_apply ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) j).comp
      (Q.contDiff.comp ((contDiff_rightLogarithmicDerivative I a ha v).comp contDiff_fst))
  · let K : E →L[ℝ] O × Z :=
      (mfderiv I 𝓘(ℝ, O × Z) e.symm (e p)).comp
        (mfderiv I I (fun g : G ↦ g * e p * g⁻¹) 1)
    calc
      (v, (0 : Z)) = K (rightLogarithmicDerivative I a p.1 v) :=
        (coordinateConjugationField_rightLogarithmicDerivative I e hs a ha b hφ hp v).symm
      _ = K (∑ j, β j p • basis j) := by
        congr 1
        exact (basis.sum_repr (rightLogarithmicDerivative I a p.1 v)).symm
      _ = ∑ j, β j p • coordinateConjugationField I e (basis j) p := by
        simp only [map_sum, map_smul]
        rfl

end Langlands.Archimedean

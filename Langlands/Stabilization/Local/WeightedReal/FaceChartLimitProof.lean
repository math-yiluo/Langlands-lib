import Langlands.Stabilization.Local.WeightedReal.FaceChartLimit
import Langlands.Stabilization.Local.WeightedReal.CorrectedHeightProof
import Langlands.Stabilization.Local.WeightedReal.ReducedWeightIntegralProof

/-! # Real face integrals on a compact coordinate region -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {X : RealJData D R a} {p : rationalPoints M}
  (C : FaceChart X p)

namespace ChartAnalysis

private def regular : Set C.domain :=
  {H | H.val ∈ regularHeights ((restrictedRoots a R).erase 0)}

private def weight (H : C.domain) (x : C.V) : ℂ :=
  X.arthurFaceWeight p H.val C.Q.val (C.representative H x)

private lemma extend_weight
    (hc : ∀ (H : C.domain) x (z : a),
      let U := leviRoots R C.Q.val
      let h := fun S => z + X.correctedHeight p H.val (C.representative H x) (C.Q.val ∪ S)
      IsFamily U a (heightFamily a h) ∧ weight C H x = familyZeroValue U a (heightFamily a h)) :
    ∃ W : C.V → ℂ, IntegrableOn W C.U C.dx ∧
      (∀ H ∈ regular C, IntegrableOn (weight C H) C.U C.dx) ∧
      ∀ A : C.domain → C.V → ℂ, Continuous (Function.uncurry A) →
        Tendsto (fun H => ∫ x in C.U, A H x * weight C H x ∂C.dx)
          (𝓝[regular C] ⟨0, C.atZero⟩) (𝓝 (∫ x in C.U, A ⟨0, C.atZero⟩ x * W x ∂C.dx)) := by
  let U := leviRoots R C.Q.val
  have hu : IsRootSet U := isRootSet_leviRoots X.A.roots C.Q.property
  have ha : IsLeviSpace U a := isLeviSpace_leviRoots_of_mem_faces X.A.roots X.A.flat C.Q.property
  obtain ⟨Λ, hΛ⟩ := (dense_weightRegular hu ha).nonempty
  let b := fun S i => -(Complex.I * (Λ (C.coefficient S i) : ℂ))
  obtain ⟨B, hB⟩ := reducedWeightIntegral U a Λ C.I b C.V C.dx C.F C.domain hu ha hΛ
  have hs := hB C.d C.W C.continuous_W C.polynomial C.nonzero
  have he (H : C.domain) (hh : H ∈ regular C) (x : C.V) (hx : x ∈ C.U)
      (hn : ∀ i, C.W H i x ≠ 0) :
      ∃ c : Finset E → StrongDual ℝ a → ℂ, IsFamily U a c ∧
        (∀ P ∈ parabolics U a, ∀ t : ℝ,
          c P (t • Λ) = Complex.exp ((∑ i, b P i * Real.log ‖C.W H i x‖) * t)) ∧
        weight C H x = familyZeroValue U a c := by
    obtain ⟨z, hz⟩ := C.heights H hh x hx hn
    obtain ⟨hf, he⟩ := hc H x z
    refine ⟨_, hf, fun P hp t => ?_, he⟩
    rw [heightFamily, hz P hp, smul_apply, smul_eq_mul, map_sum, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Complex.exp
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, map_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  let n := Module.finrank ℝ (relativeSpace U a)
  let v := fun (H : C.domain) x => ∑ j : Fin n → C.I, B j * (∏ k, Real.log ‖C.W H (j k) x‖ : ℝ)
  have h1 := hs (fun _ _ => 1) continuous_const C.K C.U C.compact C.measurable C.bounded
  refine ⟨v ⟨0, C.atZero⟩, ?_, ?_, fun A hA => ?_⟩
  · simpa only [v, one_mul] using h1.1 ⟨0, C.atZero⟩
  · intro H hh
    simpa only [one_mul] using ((h1.2.2 (regular C) (weight C) he).1 H hh).1
  · exact ((hs A hA C.K C.U C.compact C.measurable C.bounded).2.2 (regular C) (weight C) he).2 _

private lemma product_integrable (W : C.V → ℂ) (hW : IntegrableOn W C.U C.dx)
    (F : C.V × C.T → ℂ) (hF : Continuous F) :
    Integrable (fun u => W u.1 * F u) C.measure := by
  have hW' : Integrable (fun u : C.V × C.T => W u.1) C.measure :=
    (show Integrable W (C.dx.restrict C.U) from hW).comp_fst C.dt
  obtain ⟨B, hb⟩ := (C.compact.prod (isCompact_univ (X := C.T))).bddAbove_image
    hF.norm.continuousOn
  refine hW'.mul_bdd (c := B) hF.aestronglyMeasurable ?_
  have hu : ∀ᵐ u : C.V × C.T ∂C.measure, u.1 ∈ C.U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem C.measurable)
  exact hu.mono fun u h => hb (Set.mem_image_of_mem _ ⟨C.bounded h, Set.mem_univ _⟩)

private lemma product_formula (W : C.V → ℂ) (hW : IntegrableOn W C.U C.dx)
    (F : C.V × C.T → ℂ) (hF : Continuous F) :
    (∫ u, W u.1 * F u ∂C.measure) = ∫ x in C.U, (∫ t, F (x,t) ∂C.dt) * W x ∂C.dx := by
  rw [FaceChart.measure, integral_prod _ (product_integrable C W hW F hF)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_const_mul, mul_comm]

private lemma continuous_average (F : C.domain → C.V × C.T → ℂ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun u : C.domain × C.V => ∫ t, F u.1 (u.2, t) ∂C.dt) := by
  let : LocallyCompactSpace C.domain := C.isOpen_domain.locallyCompactSpace
  let A := fun (u : C.domain × C.V) (t : C.T) => F u.1 (u.2, t)
  have hA : Continuous (Function.uncurry A) :=
    hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous («μ» := C.dt) hA isCompact_univ

end ChartAnalysis

open ChartAnalysis in
theorem faceChartLimit : FaceChartLimitStatement C := by
  unfold FaceChartLimitStatement
  intro A T hl hg hr hi
  obtain ⟨W, hW, hw, ht⟩ := extend_weight C (by
    intro H x z
    obtain ⟨ha, he, _⟩ := correctedHeight X p hl hg hr hi C.Q H.val (C.representative H x) z
    exact ⟨ha, he⟩)
  let o : C.domain := ⟨0, C.atZero⟩
  let v := fun u : C.V × C.T => W u.1 * C.amplitude o u
  have hv : Integrable v C.measure := product_integrable C W hW (C.amplitude o)
    (C.amplitude_cont.comp (continuous_const.prodMk continuous_id))
  refine ⟨v, hv, fun f hf => ?_⟩
  let F := fun H u => C.amplitude H u * f (C.point H u)
  have hF : Continuous (Function.uncurry F) := C.amplitude_cont.mul (hf.comp C.point_cont)
  have hF' (H : C.domain) : Continuous (F H) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hlim : Integrable (fun u => v u * f (C.limitPoint u)) C.measure := by
    simpa only [v, F, FaceChart.limitPoint, o, mul_assoc] using product_integrable C W hW _ (hF' o)
  refine ⟨?_, hlim, ?_, ?_⟩
  · intro H hH
    simpa only [FaceChart.density, weight, F, mul_assoc] using
      product_integrable C _ (hw H hH) _ (hF' H)
  · let r : a → C.domain := fun H => if h : H ∈ C.domain then ⟨H, h⟩ else o
    have hd : ∀ᶠ H in regularApproach R a, H ∈ C.domain :=
      mem_nhdsWithin_of_mem_nhds (C.isOpen_domain.mem_nhds C.atZero)
    have hreg : ∀ᶠ H in regularApproach R a, H ∈ regularHeights T := self_mem_nhdsWithin
    have hto : Tendsto r (regularApproach R a) (𝓝[regular C] o) := by
      rw [tendsto_nhdsWithin_iff, tendsto_subtype_rng]
      constructor
      · refine (show Tendsto id (regularApproach R a) (𝓝 (0 : a)) from
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hd] with H hH
        simp only [id_eq, r, dite_eq_left hH]
      · filter_upwards [hd, hreg] with H hH h
        simpa only [regular, r, dite_eq_left hH, Set.mem_ofPred_eq] using h
    have he : (∫ u, v u * f (C.limitPoint u) ∂C.measure) =
        ∫ x in C.U, (∫ t, F o (x,t) ∂C.dt) * W x ∂C.dx := by
      simpa only [v, F, FaceChart.limitPoint, o, mul_assoc] using product_formula C W hW _ (hF' o)
    rw [he]
    refine ((ht (fun H x => ∫ t, F H (x,t) ∂C.dt) (continuous_average C F hF)).comp hto).congr' ?_
    filter_upwards [hd, hreg] with H hH h
    simp only [Function.comp_apply, FaceChart.integral, r, dite_eq_left hH]
    simpa only [F, weight, FaceChart.density, mul_assoc] using
      (product_formula C _ (hw ⟨H,hH⟩ h) _ (hF' ⟨H,hH⟩)).symm
  · intro B hb
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hlim.norm
      (hv.norm.mul_const B) ?_)
    filter_upwards [hb] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

end Langlands.Stabilization.Local.WeightedReal

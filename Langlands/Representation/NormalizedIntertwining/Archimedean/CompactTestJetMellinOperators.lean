import Langlands.Analysis.Meromorphic.CompactTestJetEvaluationSmoothness
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAmplitudeMellin

/-! # Mellin operators on finite compact test jets -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Analysis
open Langlands.TruncatedMellin (denominator)

private theorem complexToReal_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [hR : NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    (NormedSpace.complexToReal : NormedSpace ℝ E) = hR := by
  apply NormedSpace.ext
  funext r x
  change (algebraMap ℝ ℂ) r • x = r • x
  exact IsScalarTower.algebraMap_smul ℂ r x

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

private def applyJetOperator (K : Compacts W) (q : ℕ) (j : compactTestJetSpace (F := F) K q) :
    CompactTestJetOperator (F := F) K q F →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun T => T j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖j‖ fun T => (T.le_opNorm j).trans_eq (mul_comm _ _)

variable [IsScalarTower ℝ ℂ F] [CompleteSpace F]

namespace RealRankOneFourier

open Langlands.Archimedean.RealSwapLandingRankOne (cotan cotan_image cotan_injOn)

/-- The real Mellin numerator acting on finite jets through point evaluation
in a prescribed angle chart. -/
def compactTestJetCotangentOperator (K : Compacts W) (q N : ℕ) (B : ℝ → W) :
    ℂ → CompactTestJetOperator (F := F) K q F :=
  angleNumerator N (fun θ => compactTestJetPointEval K q (B θ))

/-- The cotangent numerator is holomorphic in operator norm. Applying it to
a jet recovers the cleared integral of the associated kernel on the chamber. -/
theorem compactTestJetCotangentOperator_spec (K : Compacts W) (q N : ℕ)
    (hq : N + 1 < q) {B : ℝ → W} (hB : ContDiff ℝ (N + 1) B) :
    DifferentiableOn ℂ (compactTestJetCotangentOperator (F := F) K q N B)
      {u | -((N + 1 : ℕ) : ℝ) < u.re} ∧
      ∀ {u : ℂ}, 0 < u.re → ∀ (j : compactTestJetSpace (F := F) K q) {f : ℝ → F},
        HasCotangentAmplitude f (fun θ => compactTestJetEval K q (B θ) j) u →
        Integrable f ∧ compactTestJetCotangentOperator K q N B u j =
          denominator (N + 1) u • ∫ x, f x := by
  let L := CompactTestJetOperator (F := F) K q F
  let A (θ : ℝ) : L := compactTestJetPointEval K q (B θ)
  have hComplete : CompleteSpace L := by
    change CompleteSpace (CompactTestJetOperator (F := F) K q F)
    infer_instance
  have hA₀ : ContDiff ℝ (N + 1) A := by
    have h := contDiff_compactTestJetEval (F := F) K q (N + 1) hq
    rw [Nat.cast_succ] at h
    exact h.comp hB
  have hA : @ContDiff ℝ _ ℝ _ _ L _ NormedSpace.complexToReal (N + 1) A := by
    rw [complexToReal_eq (E := L)]
    exact hA₀
  refine ⟨differentiableOn_angleNumerator N hA, ?_⟩
  intro u hu j f hf
  let θ := Function.invFunOn cotan (Ioo 0 Real.pi)
  let C (x : ℝ) : L := (Real.sin (θ x) : ℂ) ^ (u + 1) • A (θ x)
  have hC : HasCotangentAmplitude C A u := by
    intro a ha
    unfold C θ
    rw [cotan_injOn.leftInvOn_invFunOn ha]
  have hi := hC.integrable hA₀.continuous hu
  let e := applyJetOperator K q j
  have he (x : ℝ) : e (C x) = f x := by
    have hx : x ∈ cotan '' Ioo 0 Real.pi := cotan_image.symm ▸ mem_univ x
    have hθ : θ x ∈ Ioo 0 Real.pi := Function.invFunOn_mem hx
    have hcot : cotan (θ x) = x := Function.invFunOn_eq hx
    change e ((Real.sin (θ x) : ℂ) ^ (u + 1) • A (θ x)) = _
    rw [map_smul]
    change (Real.sin (θ x) : ℂ) ^ (u + 1) • compactTestJetEval K q (B (θ x)) j = _
    rw [← hf _ hθ, hcot]
  change Integrable f ∧ e (angleNumerator N A u) = _
  refine ⟨(e.integrable_comp hi).congr (Filter.Eventually.of_forall he), ?_⟩
  rw [hC.numerator_eq_smul_integral N hA hu, map_smul]
  congr 1
  rw [complexToReal_eq (E := L)]
  exact (e.integral_comp_comm hi).symm.trans (integral_congr_ae (Filter.Eventually.of_forall he))

end RealRankOneFourier

namespace ComplexRankOne

open Langlands.TruncatedMellin (differentiableOn_endpointNumerator endpointNumerator_eq_smul_mellin)

private theorem contDiffOn_polarAmplitudeAverage_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} {A : ℝ × ℝ → E}
    (hA : ContDiffOn ℝ m A (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ m (polarAmplitudeAverage A) (Ioo (-1 : ℝ) 1) := by
  classical
  let S := Icc (-Real.pi) Real.pi
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure S := volume.comap Subtype.val
  let : IsFiniteMeasure μ := ⟨by
    change volume.comap (Subtype.val : S → ℝ) univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun u hu => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hu) _
      MeasurableSet.univ, image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let j : C(S, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hslice (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      Continuous (fun θ : S => A (t, θ.val)) :=
    hA.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun _ => ⟨ht, mem_univ _⟩)
  let H (t : ℝ) : C(S, E) := if ht : t ∈ Ioo (-1 : ℝ) 1 then ⟨_, hslice t ht⟩ else 0
  have hH (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : S) : H t θ = A (t, θ.val) := by
    dsimp only [H]
    rw [dite_eq_left ht]
    rfl
  have hSmooth : ContDiffOn ℝ m H (Ioo (-1 : ℝ) 1) :=
    contDiffOn_compactFamily_of_joint j isOpen_Ioo isOpen_univ
      (fun _ => mem_univ _) hA hH
  let I : C(S, E) →L[ℝ] E := compactContinuousIntegralCLM μ
  apply (I.contDiff.comp_contDiffOn hSmooth).congr
  intro t ht
  change (∫ θ in Ioo (-Real.pi) Real.pi, A (t, θ)) = ∫ θ, H t θ ∂μ
  rw [restrict_Ioo_eq_restrict_Icc]
  simp only [hH t ht]
  exact (integral_subtype_comap measurableSet_Icc (fun θ => A (t, θ))).symm

private theorem map_mellin_polarAverage
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (e : E →L[ℂ] G) {A : ℝ × ℝ → E} (hA : Continuous A) {s : ℂ} (hs : 0 < s.re) :
    e (mellin ((Ioc 0 1).indicator (polarAmplitudeAverage A)) s) =
      mellin ((Ioc 0 1).indicator (polarAmplitudeAverage (e ∘ A))) s := by
  let B := polarAmplitudeAverage A
  have hB : Continuous B := continuous_polarAmplitudeAverage hA
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hB.continuousOn
  have hw : IntegrableOn (fun t : ℝ => t ^ (s.re - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
      Complex.ofReal_mem_slitPlane.mpr ht.1
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • B t) (Ioc 0 1) := by
    refine (hw.mul_const C).mono' ((hc.smul hB.continuousOn).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (Real.rpow_nonneg ht.1.le _)
  have hAvg (t : ℝ) : e (B t) = polarAmplitudeAverage (e ∘ A) t := by
    have hc' : Continuous (fun θ : ℝ => A (t, θ)) :=
      hA.comp (continuous_const.prodMk continuous_id)
    have hint : IntegrableOn (fun θ : ℝ => A (t, θ)) (Ioo (-Real.pi) Real.pi) :=
      (hc'.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (e.integral_comp_comm hint).symm
  simp_rw [mellin, ← Set.indicator_smul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [← e.integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => (e.map_smul _ _).trans
    (congrArg ((t : ℂ) ^ (s - 1) • ·) (hAvg t)))

/-- The complex Mellin numerator acting on finite jets through point evaluation
in a prescribed polar chart. -/
def compactTestJetPolarOperator (K : Compacts W) (q N : ℕ) (B : ℝ × ℝ → W) :
    ℂ → CompactTestJetOperator (F := F) K q F :=
  polarAmplitudeNumerator N (fun p => compactTestJetPointEval K q (B p))

/-- The polar numerator is holomorphic in operator norm. Applying it to a jet
recovers the cleared integral of an almost everywhere strongly measurable
kernel with the prescribed polar amplitude. -/
theorem compactTestJetPolarOperator_spec_of_aestronglyMeasurable (K : Compacts W) (q N : ℕ)
    (hq : N + 1 < q) {B : ℝ × ℝ → W} (hB : Continuous B)
    (hBS : ContDiffOn ℝ (N + 1) B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    DifferentiableOn ℂ (compactTestJetPolarOperator (F := F) K q N B)
      {u | -((N + 1 : ℕ) : ℝ) < (2 * u).re} ∧
      ∀ {u : ℂ}, 0 < u.re → ∀ (j : compactTestJetSpace (F := F) K q) {f : ℂ → F},
        AEStronglyMeasurable f volume →
        HasPolarAmplitude f (fun p => compactTestJetEval K q (B p) j) u →
        Integrable f ∧ compactTestJetPolarOperator K q N B u j =
          denominator (N + 1) (2 * u) • ∫ z, f z := by
  let L := CompactTestJetOperator (F := F) K q F
  let A (p : ℝ × ℝ) : L := compactTestJetPointEval K q (B p)
  have hComplete : CompleteSpace L := by
    change CompleteSpace (CompactTestJetOperator (F := F) K q F)
    infer_instance
  have hE := contDiff_compactTestJetEval (F := F) K q (N + 1) hq
  rw [Nat.cast_succ] at hE
  have hA : Continuous A := hE.continuous.comp hB
  let S := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hAS : @ContDiffOn ℝ _ (ℝ × ℝ) _ _ L _ NormedSpace.complexToReal (N + 1) A S := by
    rw [complexToReal_eq (E := L)]
    exact hE.comp_contDiffOn hBS
  have hAvg := continuous_polarAmplitudeAverage hA
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let : NormedSpace ℝ L := NormedSpace.complexToReal
  have hSm := (contDiffOn_polarAmplitudeAverage_finite (E := L) (m := N + 1)
    (A := A) (by simpa only [Nat.cast_succ] using hAS)).mono hsub
  rw [Nat.cast_succ] at hSm
  refine ⟨(differentiableOn_endpointNumerator N hSm hAvg.continuousOn).comp
    (by fun_prop) (fun _ h => h), ?_⟩
  intro u hu j f hf h
  let e := applyJetOperator K q j
  have h' : HasPolarAmplitude f (e ∘ A) u := h
  have hi := h'.integrable_of_aestronglyMeasurable hf (e.continuous.comp hA) hu
  have hs : 0 < (2 * u).re := by simpa using hu
  refine ⟨hi, ?_⟩
  change e (polarAmplitudeNumerator N A u) = _
  rw [polarAmplitudeNumerator, endpointNumerator_eq_smul_mellin N hSm hAvg.continuousOn hs,
    map_smul, map_mellin_polarAverage e hA hs,
    ← h'.integral_eq_mellin_of_continuous_amplitude (e.continuous.comp hA) hi,
    complexToReal_eq (E := F)]

/-- The polar numerator recovers the cleared integral of a continuous kernel
in the convergence half-plane. -/
theorem compactTestJetPolarOperator_spec (K : Compacts W) (q N : ℕ)
    (hq : N + 1 < q) {B : ℝ × ℝ → W} (hB : Continuous B)
    (hBS : ContDiffOn ℝ (N + 1) B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    DifferentiableOn ℂ (compactTestJetPolarOperator (F := F) K q N B)
      {u | -((N + 1 : ℕ) : ℝ) < (2 * u).re} ∧
      ∀ {u : ℂ}, 0 < u.re → ∀ (j : compactTestJetSpace (F := F) K q) {f : ℂ → F},
        Continuous f → HasPolarAmplitude f (fun p => compactTestJetEval K q (B p) j) u →
        Integrable f ∧ compactTestJetPolarOperator K q N B u j =
          denominator (N + 1) (2 * u) • ∫ z, f z := by
  obtain ⟨hD, hI⟩ :=
    compactTestJetPolarOperator_spec_of_aestronglyMeasurable (F := F) K q N hq hB hBS
  refine ⟨hD, ?_⟩
  intro u hu j f hf h
  exact hI hu j hf.aestronglyMeasurable h

end ComplexRankOne

end Langlands.NormalizedIntertwining.Archimedean

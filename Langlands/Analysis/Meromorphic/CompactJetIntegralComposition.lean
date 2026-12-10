import Langlands.Analysis.Meromorphic.CompactTestJetSlice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Finite products of weighted integrals on compact test jets -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Analysis

universe u v

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : Type u} [MeasurableSpace Y]

/-- A weighted Bochner integral of point evaluations with a continuation that
is complex Fréchet differentiable within the parameter set in operator norm
after multiplication by a specified denominator. -/
def HasCompactJetIntegralContinuation (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (K : Compacts W) (q : ℕ) (μ : Measure Y) (point : Y → W)
    (weight : Z → Y → ℂ) (denominator : Z → ℂ) (U C : Set Z) : Prop :=
  ∃ T : Z → compactTestJetSpace (F := F) K q →L[ℂ] F,
    DifferentiableOn ℂ T U ∧
      ∀ ν ∈ C, ∀ j : compactTestJetSpace (F := F) K q,
        Integrable (fun y => weight ν y • compactTestJetEval K q (point y) j) μ ∧
        T ν j = denominator ν • ∫ y, weight ν y • compactTestJetEval K q (point y) j ∂μ

variable [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

omit [NormedSpace ℝ W] in
private theorem integrable_pi_compactAmplitude
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : Fin n → Compacts W) (point : ∀ i, X i → W)
    (hp : ∀ i, Measurable (point i)) {weight : ∀ i, X i → ℂ}
    (hw : ∀ i, Integrable (weight i) (μ i))
    {A : (Fin n → W) → F} (hA : Continuous A)
    (hK : ∀ a i, a i ∉ (K i : Set W) → A a = 0) :
    Integrable (fun x : ∀ i, X i => (∏ i, weight i (x i)) • A (fun i => point i (x i)))
      (Measure.pi μ) := by
  have hP : Measurable (fun x : ∀ i, X i => fun i => point i (x i)) :=
    Measurable.of_eval (fun i => (hp i).comp (measurable_pi_apply i))
  obtain ⟨B, hB⟩ :=
    (isCompact_univ_pi fun i => (K i).isCompact).exists_bound_of_continuousOn hA.continuousOn
  apply (Integrable.fintype_prod_dep hw).smul_bdd (max B 0)
    (hA.comp_stronglyMeasurable hP.stronglyMeasurable).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  by_cases hx : (fun i => point i (x i)) ∈ (pi univ fun i => (K i : Set W))
  · exact (hB _ hx).trans (le_max_left _ _)
  · obtain ⟨i, hi⟩ : ∃ i, point i (x i) ∉ (K i : Set W) := by
      simpa only [mem_pi, mem_univ, true_implies, not_forall] using hx
    rw [hK _ i hi, norm_zero]
    exact le_max_right _ _

private theorem point_insertNth {n : ℕ} {X : Fin (n + 1) → Type u} {V : Type}
    (point : ∀ i, X i → V) (j : Fin (n + 1)) (y : X j) (z : ∀ i : Fin n, X (j.succAbove i)) :
    (fun i => point i (j.insertNth y z i)) =
      j.insertNth (point j y) (fun i => point (j.succAbove i) (z i)) := by
  funext i
  induction i using j.succAboveCases <;>
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- For a smooth amplitude supported in a product of compacts, multiply the
finite product integral by the product of the one-variable denominators.
The result has a continuation that is complex Fréchet differentiable within
`U` whenever the one-variable weighted integrals have such continuations
in operator norm for every Banach coefficient space. -/
theorem exists_differentiableOn_cleared_integral_pi
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (K : Fin n → Compacts W) (q : Fin n → ℕ) (point : ∀ i, X i → W)
    (hp : ∀ i, Measurable (point i))
    (weight : ∀ i, Z → X i → ℂ) (denominator : Fin n → Z → ℂ) (U C : Set Z)
    (hw : ∀ i ν, ν ∈ C → Integrable (weight i ν) (μ i))
    (hT : ∀ i (G : Type v) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [SMulCommClass ℝ ℂ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G],
      HasCompactJetIntegralContinuation G (K i) (q i) (μ i) (point i) (weight i)
        (denominator i) U C)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [hF : CompleteSpace F]
    {A : (Fin n → W) → F} (hA : ContDiff ℝ ∞ A)
    (hK : ∀ a i, a i ∉ (K i : Set W) → A a = 0) :
    ∃ B : Z → F, DifferentiableOn ℂ B U ∧
      ∀ ν ∈ C, Integrable
        (fun x : ∀ i, X i => (∏ i, weight i ν (x i)) • A (fun i => point i (x i)))
        (Measure.pi μ) ∧
      B ν = (∏ i, denominator i ν) •
        ∫ x : ∀ i, X i, (∏ i, weight i ν (x i)) • A (fun i => point i (x i)) ∂Measure.pi μ := by
  classical
  induction n generalizing F with
  | zero =>
    let a : Fin 0 → W := fun i => i.elim0
    refine ⟨fun _ => A a, differentiableOn_const _, fun ν hν => ⟨?_, ?_⟩⟩
    · exact integrable_pi_compactAmplitude K point hp (fun i => hw i ν hν) hA.continuous hK
    · have hconst (x : ∀ i, X i) : (fun i => point i (x i)) = a := Subsingleton.elim _ _
      simp [hconst, measureReal_def]
  | succ n ih =>
    let head : Fin (n + 1) := 0
    let next := head.succAbove
    let S := (Fin n → W) × W
    let Am : S → F := fun a => A (head.insertNth a.2 a.1)
    have hmerge : ContDiff ℝ ∞ (fun a : S => (head.insertNth a.2 a.1 : Fin (n + 1) → W)) := by
      apply contDiff_pi.mpr
      refine head.forall_iff_succAbove.mpr ⟨?_, fun j => ?_⟩
      · simpa only [Fin.insertNth_apply_same] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : S → W))
      · simp only [Fin.insertNth_apply_succAbove]
        exact (ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp
          (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : S → Fin n → W))
    have hAm : ContDiffOn ℝ ∞ Am (univ ×ˢ univ) := (hA.comp hmerge).contDiffOn
    have hAmK : ∀ a ∈ (univ : Set (Fin n → W)), EqOn (fun w => Am (a, w)) 0
        (K head : Set W)ᶜ := by
      intro a _ w hw'
      change w ∉ (K head : Set W) at hw'
      exact hK _ head (by simpa only [Fin.insertNth_apply_same] using hw')
    let G := compactTestJetSpace (F := F) (K head) (q head)
    let Ajet : (Fin n → W) → G := compactTestJetSlice (K head) (q head) hAm hAmK
    have hAjet : ContDiff ℝ ∞ Ajet :=
      contDiffOn_univ.mp (contDiffOn_compactTestJetSlice (K head) (q head) isOpen_univ hAm hAmK)
    have hAjet_eval (a : Fin n → W) (w : W) :
        compactTestJetEval (K head) (q head) w (Ajet a) = A (head.insertNth w a) :=
      compactTestJetEval_slice (K head) (q head) hAm hAmK (mem_univ a) w
    have hAjetK : ∀ a i, a i ∉ (K (next i) : Set W) → Ajet a = 0 := by
      intro a i hi
      apply compactTestJetEval_separates (K head) (q head)
      intro w
      rw [hAjet_eval, map_zero]
      exact hK _ (next i) (by simpa only [next, Fin.insertNth_apply_succAbove] using hi)
    have hG : CompleteSpace G :=
      (isClosed_compactTestJetSpace (F := F) (K head) (q head)).isComplete.completeSpace_coe
    obtain ⟨J, hJ, hJp⟩ := ih (F := G) (hF := hG) (fun i => μ (next i)) (K ∘ next)
      (q ∘ next) (fun i => point (next i)) (fun i => hp (next i))
      (fun i => weight (next i)) (denominator ∘ next)
      (fun i => hw (next i)) (fun i => hT (next i)) hAjet hAjetK
    obtain ⟨T, hTD, hTp⟩ := hT head F
    refine ⟨fun ν => T ν (J ν), hTD.clm_apply hJ, fun ν hν => ⟨?_, ?_⟩⟩
    · exact integrable_pi_compactAmplitude K point hp (fun i => hw i ν hν) hA.continuous hK
    · let P (x : ∀ i, X i) : F := (∏ i, weight i ν (x i)) • A (fun i => point i (x i))
      have hP : Integrable P (Measure.pi μ) :=
        integrable_pi_compactAmplitude K point hp (fun i => hw i ν hν) hA.continuous hK
      let μTail := Measure.pi (fun i : Fin n => μ (next i))
      let _ : SFinite μTail := inferInstanceAs
        (SFinite (Measure.pi (fun i : Fin n => μ (next i))))
      let e := (MeasurableEquiv.piFinSuccAbove X head).symm
      have he : MeasurePreserving e ((μ head).prod μTail) (Measure.pi μ) :=
        (measurePreserving_piFinSuccAbove μ head).symm
      obtain ⟨hJInt, hJν⟩ := hJp ν hν
      have hpoint (y : X head) :
          weight head ν y • compactTestJetEval (K head) (q head) (point head y) (J ν) =
            (∏ i : Fin n, denominator (next i) ν) • ∫ z, P (e (y, z)) ∂μTail := by
        let E : G →L[ℂ] F := compactTestJetEval (F := F) (K head) (q head) (point head y)
        change weight head ν y • E (J ν) = _
        have hMap := @ContinuousLinearMap.integral_comp_comm
          _ G F _ _ ℂ _ _ _ _ _ _ _ _ (by exact hG) E _ hJInt
        rw [hJν, map_smul]
        erw [← hMap]
        rw [smul_comm, ← integral_smul]
        congr 1
        apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        simp only [E, map_smul, P, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, point_insertNth, head.prod_univ_succAbove,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_smul, next]
        erw [hAjet_eval]
      have hPprod : Integrable (fun z => P (e z)) ((μ head).prod μTail) :=
        (he.integrable_comp_emb e.measurableEmbedding).mpr hP
      change T ν (J ν) = (∏ i, denominator i ν) • ∫ x, P x ∂Measure.pi μ
      rw [(hTp ν hν (J ν)).2]
      simp_rw [hpoint]
      rw [integral_smul, ← integral_prod (fun z => P (e z)) hPprod, he.integral_comp',
        head.prod_univ_succAbove, mul_smul]

end Langlands.Analysis

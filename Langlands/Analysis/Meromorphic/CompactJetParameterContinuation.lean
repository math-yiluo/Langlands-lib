import Langlands.Analysis.Meromorphic.CompactJetIntegralComposition
import Langlands.Analysis.Meromorphic.CompactTestJetEvaluationSmoothness
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Weighted continuations with holomorphic amplitudes -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

universe u v

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z]
  [IsScalarTower ℝ ℂ Z]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]

/-- The complex-linearity defect of the real derivative of point evaluation.
For fixed location, scalar, and direction this is a continuous complex-linear
map on the compact jet space. -/
def compactTestJetCauchyRiemann (K : Compacts Z) (q : ℕ) (z : Z) (c : ℂ) (w : Z) :
    compactTestJetSpace (F := F) K q →L[ℂ] F :=
  let d := fderiv ℝ (compactTestJetPointEval (F := F) K q) z
  d (c • w) - c • d w

/-- Continue a finite product integral whose amplitude is jointly smooth and
holomorphic in the parameter on `U`. The amplitude also has fixed compact
support in the parameter variable, where holomorphy is required only on `U`.
Treat the parameter as a separate variable in a compact jet coefficient
space. Its Cauchy–Riemann identities persist by holomorphic uniqueness,
allowing restriction to the diagonal. -/
theorem exists_differentiableOn_cleared_integral_pi_of_parameter
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] [CompleteSpace F]
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (K : Fin n → Compacts W) (q : Fin n → ℕ) (point : ∀ i, X i → W)
    (hp : ∀ i, Measurable (point i))
    (weight : ∀ i, Z → X i → ℂ) (denominator : Fin n → Z → ℂ) {U C : Set Z}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hC : IsOpen C) (hne : (U ∩ C).Nonempty)
    (hw : ∀ i ν, ν ∈ C → Integrable (weight i ν) (μ i))
    (hT : ∀ i (G : Type v) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [SMulCommClass ℝ ℂ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G],
      HasCompactJetIntegralContinuation G (K i) (q i) (μ i) (point i) (weight i)
        (denominator i) U C)
    (KZ : Compacts Z) {A : (Fin n → W) × Z → F} (hA : ContDiff ℝ ∞ A)
    (hAz : ∀ a, DifferentiableOn ℂ (fun z => A (a, z)) U)
    (hKZ : ∀ a z, z ∉ (KZ : Set Z) → A (a, z) = 0)
    (hK : ∀ a z i, a i ∉ (K i : Set W) → A (a, z) = 0) :
    ∃ B : Z → F, DifferentiableOn ℂ B U ∧
      ∀ ν ∈ C, B ν = (∏ i, denominator i ν) •
        ∫ x : ∀ i, X i, (∏ i, weight i ν (x i)) • A ((fun i => point i (x i)), ν)
          ∂Measure.pi μ := by
  let G : Type v := compactTestJetSpace (F := F) KZ 2
  let hG : CompleteSpace G :=
    (isClosed_compactTestJetSpace (F := F) KZ 2).isComplete.completeSpace_coe
  have hAs : ContDiffOn ℝ ∞ A (univ ×ˢ univ) := hA.contDiffOn
  have hKs : ∀ a ∈ (univ : Set (Fin n → W)), EqOn (fun z => A (a, z)) 0 (KZ : Set Z)ᶜ :=
    fun a _ z hz => hKZ a z hz
  let L : (Fin n → W) → G := compactTestJetSlice KZ 2 hAs hKs
  have hL : ContDiff ℝ ∞ L :=
    contDiffOn_univ.mp (contDiffOn_compactTestJetSlice KZ 2 isOpen_univ hAs hKs)
  let ev : Z → G →L[ℂ] F := compactTestJetPointEval KZ 2
  have hev (a : Fin n → W) (z : Z) : ev z (L a) = A (a, z) :=
    compactTestJetEval_slice KZ 2 hAs hKs (mem_univ a) z
  have hLK (a : Fin n → W) (i : Fin n) (ha : a i ∉ (K i : Set W)) : L a = 0 := by
    apply compactTestJetEval_separates KZ 2
    intro z
    change ev z (L a) = ev z 0
    rw [hev, map_zero]
    exact hK a z i ha
  obtain ⟨J, hJ, hJC⟩ := exists_differentiableOn_cleared_integral_pi (F := G) (hF := hG) μ K q point hp
    weight denominator U C hw hT hL hLK
  let R : (G →L[ℂ] F) →L[ℝ] (G →L[ℝ] F) :=
    ContinuousLinearMap.restrictScalarsL ℂ G F ℝ ℝ
  have heD : Differentiable ℝ ev :=
    (contDiff_compactTestJetEval (F := F) KZ 2 1 (by decide)).differentiable (by simp)
  have heR (z : Z) : HasFDerivAt (fun t => R (ev t)) (R.comp (fderiv ℝ ev z)) z := by
    change HasFDerivAt (R ∘ ev) (R.comp (fderiv ℝ ev z)) z
    have hRAt : HasFDerivAt (⇑R) R (ev z) := R.hasFDerivAt
    exact hRAt.comp z (heD z).hasFDerivAt
  have hCR (z : Z) (hz : z ∈ U) (c : ℂ) (w : Z) (a : Fin n → W) :
      compactTestJetCauchyRiemann KZ 2 z c w (L a) = 0 := by
    have hD := ((heR z).clm_apply (hasFDerivAt_const (x := z) (L a))).fderiv
    have hA' : DifferentiableAt ℂ (fun t => ev t (L a)) z := by
      simpa only [hev] using (hAz a z hz).differentiableAt (hU.mem_nhds hz)
    have hd := hA'.fderiv_restrictScalars ℝ
    change fderiv ℝ (fun t => ev t (L a)) z = _ at hD
    rw [hD] at hd
    have h (v : Z) : (fderiv ℝ ev z v) (L a) = fderiv ℂ (fun t => ev t (L a)) z v := by
      simpa [R, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hd v
    change ((fderiv ℝ ev z) (c • w)) (L a) - c • (fderiv ℝ ev z w) (L a) = 0
    rw [h, h, map_smul, sub_self]
  have hJCR (z : Z) (hz : z ∈ U) (c : ℂ) (w : Z) (ν : Z) (hν : ν ∈ U) :
      compactTestJetCauchyRiemann KZ 2 z c w (J ν) = 0 := by
    let M : G →L[ℂ] F := compactTestJetCauchyRiemann KZ 2 z c w
    have hD : DifferentiableOn ℂ (fun t => M (J t)) U :=
      M.differentiable.comp_differentiableOn hJ
    have hML (a : Fin n → W) : M (L a) = 0 := hCR z hz c w a
    have hzero : EqOn (fun t => M (J t)) 0 (U ∩ C) := by
      intro t ht
      have hI := hJC t ht.2
      change M (J t) = 0
      rw [hI.2, map_smul, ← M.integral_comp_comm hI.1]
      simp only [map_smul, hML, smul_zero, integral_zero]
    change M (J ν) = 0
    by_contra hn
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℂ (M (J ν)) (norm_ne_zero_iff.mpr hn)
    have hℓD : DifferentiableOn ℂ (fun t => ℓ (M (J t))) U :=
      ℓ.differentiable.comp_differentiableOn hD
    have hℓzero := Meromorphic.differentiableOn_eqOn_zero_of_isPreconnected hℓD hU hUc
      (hU.inter hC) inter_subset_left hne (fun t ht => by simp [hzero ht]) hν
    exact norm_ne_zero_iff.mpr hn (Complex.ofReal_eq_zero.mp (hℓ.symm.trans hℓzero))
  refine ⟨fun ν => ev ν (J ν), ?_, ?_⟩
  · intro z hz
    have hJD := (hJ z hz).differentiableAt (hU.mem_nhds hz)
    have hd := (heR z).clm_apply (hJD.hasFDerivAt.restrictScalars ℝ)
    change HasFDerivAt (fun t => ev t (J t)) _ z at hd
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_iff_restrictScalars ℝ hd.differentiableAt).mpr
    let D : Z →L[ℝ] F := (R (ev z)).comp ((fderiv ℂ J z).restrictScalars ℝ) +
      (R.comp (fderiv ℝ ev z)).flip (J z)
    have hsmul (c : ℂ) (w : Z) : D (c • w) = c • D w := by
      have h := hJCR z hz c w z hz
      change (fderiv ℝ ev z (c • w)) (J z) - c • (fderiv ℝ ev z w) (J z) = 0 at h
      change ev z (fderiv ℂ J z (c • w)) + (fderiv ℝ ev z (c • w)) (J z) =
        c • (ev z (fderiv ℂ J z w) + (fderiv ℝ ev z w) (J z))
      rw [map_smul, map_smul, sub_eq_zero.mp h, smul_add]
    let D' : Z →L[ℂ] F :=
      { toFun := D
        map_add' := D.map_add
        map_smul' := hsmul
        cont := D.continuous }
    exact ⟨D', hd.fderiv.symm⟩
  · intro ν hν
    obtain ⟨hint, hEq⟩ := hJC ν hν
    change ev ν (J ν) = _
    rw [hEq, map_smul, ← (ev ν).integral_comp_comm hint]
    simp only [map_smul, hev]

end Langlands.Analysis

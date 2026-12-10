import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Representation.RealReductive.UnitaryLieCartanCharacteristicEquations
import Langlands.Representation.RealReductive.UnitaryRankOneOddDerivatives
import Langlands.Representation.RealReductive.UnitarySignatureTraceHaar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Weighted orbital integrals on rank-two normal lines -/

open Filter Function Langlands.Analysis Langlands.Shimura Matrix MeasureTheory Set Topology
open scoped ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

theorem iteratedDeriv_affineLine
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {x v : E} {t : ℝ} (ht : x + t • v ∈ s) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ => f (x + u • v)) t =
      iteratedFDeriv ℝ j f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let u := (fun z : E => x + z) ⁻¹' s
  have hu : IsOpen u := hs.preimage (continuous_const.add continuous_id)
  have hu' : IsOpen (L ⁻¹' u) := hu.preimage L.continuous
  have hg : ContDiffOn ℝ ∞ (fun z : E => f (x + z)) u :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have h := L.iteratedFDerivWithin_comp_right hg hu.uniqueDiffOn hu'.uniqueDiffOn
    (show L t ∈ u from ht) (by simp : (j : ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen j hu' (show t ∈ L ⁻¹' u from ht),
    iteratedFDerivWithin_of_isOpen j hu (show L t ∈ u from ht),
    iteratedFDeriv_comp_add_left] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j ((fun z : E => f (x + z)) ∘ L) t (fun _ => 1) = _
  rw [h]
  simp [L]

local notation "M" m:max => Matrix (Fin m) (Fin m) ℂ
local notation "U" m:max s:max => signatureUnitary m s

private local instance (m s : ℕ) : MeasurableSpace (U m s) := borel _
private local instance (m s : ℕ) : BorelSpace (U m s) := ⟨rfl⟩

/-- The signature-group orbital integral on an angular line, weighted by
the Vandermonde of the size-two traceless line. -/
def unitarySignatureWeightedLineOrbital {m s : ℕ} (F : M m → ℂ) (v : Fin m → ℝ)
    (t : ℝ) : ℂ :=
  (2 * (t : ℂ) * Complex.I) *
    ∫ g : U m s, F ((g⁻¹).val.val *
      Matrix.diagonal (fun a => ((t * v a : ℝ) : ℂ) * Complex.I) * g.val.val)
      ∂signatureTraceHaar m s

private theorem contDiff_signatureWeightedLineOrbital {m s : ℕ} [CompactSpace (U m s)]
    {F : M m → ℂ} (hF : ContDiff ℝ ∞ F) (v : Fin m → ℝ) :
    ContDiff ℝ ∞ (unitarySignatureWeightedLineOrbital (s := s) F v) := by
  let X : M m := Matrix.diagonal fun a => (v a : ℂ) * Complex.I
  let Xg (g : U m s) : M m := (g⁻¹).val.val * X * g.val.val
  let L (g : U m s) : ℝ →L[ℝ] M m := (ContinuousLinearMap.id ℝ ℝ).smulRight (Xg g)
  have hg : Continuous fun g : U m s => g.val.val :=
    Units.continuous_val.comp continuous_subtype_val
  have hXg : Continuous Xg := ((hg.comp continuous_inv).mul continuous_const).mul hg
  have hL : Continuous L := continuous_clm_apply.mpr fun t => continuous_const.smul hXg
  have h := (compactLinearParameterIntegral (U m s) ℝ (M m) (signatureTraceHaar m s)
    univ isCompact_univ univ isOpen_univ univ isOpen_univ (fun _ => 1) continuous_const
    L hL F hF.contDiffOn (fun _ _ _ _ => mem_univ _)).1
  have hI := contDiffOn_univ.mp h
  simp only [setIntegral_univ, one_mul] at hI
  have he (t : ℝ) : Matrix.diagonal (fun a => ((t * v a : ℝ) : ℂ) * Complex.I) = t • X := by
    ext a b
    by_cases hab : a = b <;> simp [X, hab, Complex.real_smul, mul_assoc]
  unfold unitarySignatureWeightedLineOrbital
  simp_rw [he, mul_smul_comm, smul_mul_assoc]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).mul hI

/-- Trace-normalized integration on a singleton product is integration
against the signature group's trace-normalized measure. -/
theorem unitaryLieTorusOrbitGroupIntegral_signatureTraceHaar_singleton
    (m s : ℕ) (F : ProductMatrices PUnit.{1} m → ℂ) (θ : TorusAngles PUnit.{1} m) :
    unitaryLieTorusOrbitGroupIntegral
        (unitaryLieFactorProductMeasure (fun _ : PUnit.{1} => s) (fun _ => signatureTraceHaar m s))
        F θ =
      ∫ g : U m s, F (fun _ => (g⁻¹).val.val *
        Matrix.diagonal (fun a => (θ (default, a) : ℂ) * Complex.I) * g.val.val)
        ∂signatureTraceHaar m s := by
  let p (_ : PUnit.{1}) := s
  rw [unitaryLieTorusOrbitGroupIntegral_eq_singleFactor]
  have h : (unitaryLieFactorProductMeasure p (fun _ => signatureTraceHaar m s)).map
      (unitarySingleFactorEquiv p) = signatureTraceHaar m s := by
    let e := unitaryProductFactorEquiv (n := m) p
    let f := unitarySingleFactorEquiv (n := m) p
    change Measure.map f.toHomeomorph.toMeasurableEquiv
      (Measure.map e.symm.toHomeomorph.toMeasurableEquiv _) = _
    rw [Measure.map_map f.toHomeomorph.toMeasurableEquiv.measurable
      e.symm.toHomeomorph.toMeasurableEquiv.measurable]
    rw [show (f.toHomeomorph.toMeasurableEquiv ∘ e.symm.toHomeomorph.toMeasurableEquiv) =
        (MeasurableEquiv.piUnique (fun _ : PUnit.{1} => U m s) : (PUnit.{1} → U m s) → U m s) by
      funext g
      change e (e.symm g) default = g default
      rw [e.apply_symm_apply]]
    exact (measurePreserving_piUnique (fun _ : PUnit.{1} => signatureTraceHaar m s)).map_eq
  rw [h]

private theorem rankOneLine_regular {t : ℝ} (ht : t ≠ 0) :
    unitaryRankOneCartanLine (ι := PUnit.{1}) t ∈ unitaryLieRegularAngles := by
  intro i a b hab
  fin_cases a <;> fin_cases b <;> simp [unitaryRankOneCartanLine] at hab ⊢
  all_goals exact ht (by linarith)

set_option maxHeartbeats 500000 in
/-- On the size-two traceless line all derivatives of the weighted integral
are bounded near zero. Every odd derivative has a limit through the
punctured line. -/
theorem unitarySignatureWeightedLineOrbital_rankTwo {m s : ℕ} (hm : m = 2)
    {v : Fin m → ℝ} (hv : ∀ a : Fin 2, v ((finCongr hm).symm a) = if a = 0 then 1 else -1)
    {F : M m → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    let f := unitarySignatureWeightedLineOrbital (s := s) F v
    ContDiffOn ℝ ∞ f ({0} : Set ℝ)ᶜ ∧
      (∀ j, IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) (norm ∘ iteratedDeriv j f)) ∧
      (∀ j, ∃ c : ℂ, Tendsto (iteratedDeriv (2 * j + 1) f) (𝓝[≠] (0 : ℝ)) (𝓝 c)) := by
  intro f
  subst m
  by_cases hs : s = 1
  · subst s
    let p (_ : PUnit.{1}) := 1
    let μ := unitaryLieFactorProductMeasure p (fun _ => signatureTraceHaar 2 1)
    let : μ.IsHaarMeasure := isHaarMeasure_unitaryLieFactorProductMeasure p _
    let W : TestFunction (E := ProductMatrices PUnit.{1} 2) ⊤ ℂ ⊤ :=
      ⟨fun X => F (X default), hF.comp (contDiff_apply ℝ _ default),
        hS.comp_isClosedEmbedding
          ((ContinuousLinearMap.proj default :
            ProductMatrices PUnit.{1} 2 →L[ℝ] M 2).isClosedEmbedding_of_injective
              (LinearMap.ker_eq_bot.mpr
                (fun _ _ he => funext fun i => by cases i; exact he))), subset_univ _⟩
    let L := (unitaryRankOneCartanLine (ι := PUnit.{1})).toContinuousLinearMap
    let Φ := unitaryWeightedLieOrbital μ W
    have hline (t : ℝ) (a : Fin 2) : L t (default, a) = t * v a := by
      have ha := hv a
      change v a = _ at ha
      change (if a = 0 then t else -t) = _
      rw [ha]
      split_ifs <;> ring
    have he : f = Φ ∘ L := by
      funext t
      change unitarySignatureWeightedLineOrbital F v t = unitaryWeightedLieOrbital μ W (L t)
      rw [unitaryWeightedLieOrbital, show unitaryLieVandermonde (L t) =
        2 * (t : ℂ) * Complex.I from unitaryLieVandermonde_rankOneCartanLine t]
      rw [unitaryLieTorusOrbitGroupIntegral_signatureTraceHaar_singleton 2 1]
      simp only [unitarySignatureWeightedLineOrbital, hline]
      rfl
    have hΦ : ContDiffOn ℝ ∞ Φ unitaryLieRegularAngles := fun θ hθ =>
      (contDiffAt_unitaryWeightedLieOrbital μ W.contDiff W.hasCompactSupport hθ).contDiffWithinAt
    have hregular : MapsTo L ({0} : Set ℝ)ᶜ unitaryLieRegularAngles :=
      fun _ ht => rankOneLine_regular ht
    have htend : Tendsto L (𝓝[≠] (0 : ℝ))
        (𝓝[unitaryLieRegularAngles] (0 : TorusAngles PUnit.{1} 2)) := by
      rw [← L.map_zero]
      exact L.continuous.continuousWithinAt.tendsto_nhdsWithin hregular
    have hderiv (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
        iteratedDeriv j f t = iteratedFDeriv ℝ j Φ (L t) (fun _ => L 1) := by
      have hLt (z : ℝ) : L z = (0 : TorusAngles PUnit.{1} 2) + z • L 1 := by
        rw [zero_add, ← map_smul, smul_eq_mul, mul_one]
      rw [he, show Φ ∘ L = (fun z : ℝ => Φ ((0 : TorusAngles PUnit.{1} 2) + z • L 1)) by
        funext z; exact congrArg Φ (hLt z)]
      have hxt : (0 : TorusAngles PUnit.{1} 2) + t • L 1 ∈ unitaryLieRegularAngles := by
        rw [← hLt]
        exact rankOneLine_regular ht
      rw [iteratedDeriv_affineLine isOpen_unitaryLieRegularAngles hΦ hxt j, ← hLt]
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact hΦ.comp L.contDiff.contDiffOn hregular
    · intro j
      obtain ⟨B, hB, hbound⟩ := exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital μ
        W.contDiff W.hasCompactSupport (r := 1) zero_le_one j
      have hnorm : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖L t‖ ≤ 1 := by
        have hball := (htend.mono_right nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds (0 : TorusAngles PUnit.{1} 2) zero_lt_one)
        exact hball.mono fun t ht => le_of_lt (by simpa [Metric.mem_ball] using ht)
      apply isBoundedUnder_of_eventually_le (a := B * ∏ _ : Fin j, ‖L 1‖)
      filter_upwards [eventually_mem_nhdsWithin, hnorm] with t (ht : t ≠ 0) hnt
      change ‖iteratedDeriv j f t‖ ≤ _
      rw [hderiv j ht]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound (L t) (rankOneLine_regular ht) hnt)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    · intro j
      have h := (tendsto_unitaryRankOneOddDerivative μ
        (hasTraceDensity_signatureTraceHaar_product p) W j).comp htend
      refine ⟨_, h.congr' ?_⟩
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact (hderiv (2 * j + 1) ht).symm
  · let : CompactSpace (U 2 s) := compactSpace_signatureUnitary_of_definite 2 s (by omega)
    have hf : ContDiff ℝ ∞ f := contDiff_signatureWeightedLineOrbital hF v
    have hl (j : ℕ) : Tendsto (iteratedDeriv j f) (𝓝[≠] (0 : ℝ))
        (𝓝 (iteratedDeriv j f 0)) :=
      (hf.continuous_iteratedDeriv j (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨hf.contDiffOn, fun j => (hl j).norm.isBoundedUnder_le, fun j => ⟨_, hl _⟩⟩

end

end Langlands.RealReductive

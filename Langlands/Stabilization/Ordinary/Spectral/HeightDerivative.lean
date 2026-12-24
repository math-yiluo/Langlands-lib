import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Stabilization.Local.Schwartz.Rationality
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fourier decay along real linear forms on the height space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open MeasureTheory Langlands.Stabilization.Local.Spectral
open Langlands.Stabilization.Local.Schwartz
open scoped ContDiff

namespace Langlands.Stabilization.Ordinary.Spectral

universe v
variable {V : Type v} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {F : RealTorus Λ → ℂ}

/-- Differentiation on the imaginary torus in the direction `l`. -/
def heightDerivative (l : V →ₗ[ℝ] ℝ) (F : RealTorus Λ → ℂ) (t : RealTorus Λ) : ℂ :=
  deriv (fun u : ℝ => F (QuotientAddGroup.mk (u • l) + t)) 0

theorem continuous_of_torusSmooth (hΛ : FullLattice Λ) (hF : TorusSmooth F) :
    Continuous F := by
  obtain ⟨n, b, _⟩ := hΛ
  apply (QuotientAddGroup.isQuotientMap_mk (periods Λ)).continuous_iff.mpr
  have hc : Continuous (fun l : V →ₗ[ℝ] ℝ => fun i => l (b i)) :=
    continuous_pi fun i => (continuous_apply (b i)).comp
      (show Continuous (dualValues (V := V)) from continuous_induced_dom)
  have he (l : V →ₗ[ℝ] ℝ) : ∑ i, l (b i) • b.coord i = l := by
    apply b.ext
    intro j
    simp
  simpa only [Function.comp_def, he] using (hF n b.coord).continuous.comp hc

variable (l : V →ₗ[ℝ] ℝ)

private theorem smooth_lift (hF : TorusSmooth F) {n : ℕ} (e : Fin n → (V →ₗ[ℝ] ℝ)) :
    ContDiff ℝ ∞ fun p : (Fin n → ℝ) × ℝ =>
      F (QuotientAddGroup.mk (p.2 • l) + QuotientAddGroup.mk (∑ i, p.1 i • e i)) := by
  have hc : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => Fin.cons p.2 p.1 : _ → Fin (n+1) → ℝ) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa using (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := Fin n → ℝ) (F := ℝ))
    | succ j => simp only [Fin.cons_succ]; fun_prop
  simpa only [Function.comp_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    QuotientAddGroup.mk_add] using (hF (n+1) (Fin.cons l e)).comp hc

theorem smooth_heightDerivative (hF : TorusSmooth F) : TorusSmooth (heightDerivative l F) := by
  intro n e
  let g := fun (s : Fin n → ℝ) (u : ℝ) =>
    F (QuotientAddGroup.mk (u • l) + QuotientAddGroup.mk (∑ i, s i • e i))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := smooth_lift l hF e
  have hd : ContDiff ℝ ∞ fun s => fderiv ℝ (g s) 0 :=
    hg.fderiv (g := fun _ => 0) contDiff_const (by simp)
  exact hd.clm_apply (contDiff_const (c := (1 : ℝ)))

theorem hasDerivAt_height (hF : TorusSmooth F) (t : RealTorus Λ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => F (QuotientAddGroup.mk (r • l) + t))
      (heightDerivative l F (QuotientAddGroup.mk (u • l) + t)) u := by
  let g := fun r : ℝ => F (QuotientAddGroup.mk (r • l) + t)
  have hg : ContDiff ℝ ∞ g := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective t
    have hc : ContDiff ℝ ∞ (fun r : ℝ => ((1 : Fin 1 → ℝ), r)) := by fun_prop
    simpa [Function.comp_def, g, ha] using (smooth_lift l hF (fun _ : Fin 1 => a)).comp hc
  have he : heightDerivative l F (QuotientAddGroup.mk (u • l) + t) = deriv g u := by
    simpa [g, add_smul, add_assoc, heightDerivative] using deriv_comp_add_const g u 0
  rw [he]
  exact ((hg.differentiable (by simp)) u).hasDerivAt

variable (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]

private theorem translated_coefficient (F : RealTorus Λ → ℂ) (x : Λ) (u : ℝ) :
    (∫ t, F (QuotientAddGroup.mk (u • l) + t) * phase (-x) t ∂σ) =
      Complex.exp (((u * l x : ℝ) : ℂ) * Complex.I) * torusCoefficient σ F x := by
  let a := (QuotientAddGroup.mk (u • l) : RealTorus Λ)
  have hp : Complex.exp (((u * l x : ℝ) : ℂ) * Complex.I) * phase (-x) a = 1 := by
    unfold a
    rw [phase_mk, ← Complex.exp_add]
    simp
  rw [torusCoefficient, ← integral_add_left_eq_self (μ := σ) (fun t => F t * phase (-x) t) a,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [phase_add, mul_left_comm, ← mul_assoc _ (phase (-x) a), hp, one_mul]

private theorem phase_unit (x : Λ) (t : RealTorus Λ) : ‖phase x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

variable [IsProbabilityMeasure σ]

theorem heightDerivative_coefficient (hΛ : FullLattice Λ) (hF : TorusSmooth F) (x : Λ) :
    torusCoefficient σ (heightDerivative l F) x =
      (l x : ℂ) * Complex.I * torusCoefficient σ F x := by
  let := hΛ.compact
  let g := fun (A : RealTorus Λ → ℂ) (u : ℝ) (t : RealTorus Λ) =>
    A (QuotientAddGroup.mk (u • l) + t) * phase (-x) t
  have hg {A : RealTorus Λ → ℂ} (hA : TorusSmooth A) (u : ℝ) : Continuous (g A u) :=
    ((continuous_of_torusSmooth hΛ hA).comp (continuous_const.add continuous_id)).mul
      (phase_continuous _)
  have hd := smooth_heightDerivative l hF
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_torusSmooth hΛ hd).continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := σ) (F := g F) (F' := g (heightDerivative l F)) (s := Set.univ)
    (x₀ := (0 : ℝ)) (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun u => (hg hF u).aestronglyMeasurable)
    ((hg hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg hd 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t u _ => by
      simp only [g, norm_mul, phase_unit, mul_one]
      exact hC _ (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun t u _ => (hasDerivAt_height l hF t u).mul_const _)).2
  have he := ((((hasDerivAt_id' (0 : ℝ)).mul_const (l x)).ofReal_comp.mul_const
    Complex.I).cexp).mul_const (torusCoefficient σ F x)
  have hgt : (fun u => ∫ t, g F u t ∂σ) =
      fun u : ℝ => Complex.exp (((u * l x : ℝ) : ℂ) * Complex.I) * torusCoefficient σ F x :=
    funext (translated_coefficient l σ F x)
  rw [hgt] at h
  simpa [g, torusCoefficient] using h.unique he

theorem rapid_torusCoefficient (hΛ : FullLattice Λ) (hF : TorusSmooth F) :
    RapidlyDecreasing (torusCoefficient σ F) := by
  let := hΛ.compact
  intro m k
  induction k generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_of_torusSmooth hΛ hF).continuousOn
    refine ⟨C * σ.real Set.univ, fun x => ?_⟩
    rw [pow_zero, one_mul, torusCoefficient]
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, phase_unit, mul_one]
    exact hC t (Set.mem_univ _)
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih (smooth_heightDerivative m hF)
    refine ⟨C, fun x => ?_⟩
    specialize hC x
    rw [heightDerivative_coefficient m σ hΛ hF, norm_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← pow_succ] at hC
    exact hC

theorem rapid_weightedFourier (hΛ : FullLattice Λ) {κ : Type v} {coroot : κ → V}
    {c : Λ → ℂ} (hc : IsWeightedFourier σ coroot c) : RapidlyDecreasing c := by
  obtain ⟨_, _, hf, rfl⟩ := hc
  exact rapid_torusCoefficient σ hΛ hf

end Langlands.Stabilization.Ordinary.Spectral

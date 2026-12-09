import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Global.ArchimedeanCasimirCartan
import Langlands.Global.CompactAdditiveAverageDifferences

/-! # Finite differences along lifted archimedean matrix lines -/

noncomputable section

universe u v

open Langlands.Global Filter Set Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Global.ArchimedeanGL

/-- The real-linear enveloping generator of an actual direction in mixed matrix coordinates. -/
def matrixDirectionGenerator (K : Type u) [Field K] [NumberField K] (r : ℕ) :
    ArchimedeanMatrix K r →ₗ[ℝ] EnvelopingAlgebra K r :=
  (realEnvelopingGenerator K r).toLinearMap.comp (realLieAlgebraToMatrix K r).symm.toLinearMap

end Langlands.Global.ArchimedeanGL

namespace Langlands.Covering.GenuineAutomorphic

open ArchimedeanGL (EnvelopingAlgebra matrixDirectionGenerator realLieAlgebraToMatrix
  coordinateExtension coordinateExtension_contDiffAt)

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {φ : E → ℂ}

local notation "M" => ArchimedeanMatrix K r
local notation "gen" => matrixDirectionGenerator K r
local notation "height" => AdelicMatrixHeight.height K r

omit [IsTopologicalGroup E] in
private theorem hasDerivAt_of_lifted_archimedeanLine (hp : IsOpenMap p)
    (hf : IsArchimedeanSmooth p φ) (c : Multiplicative ℝ →ₜ* E) (Z : M)
    (hfin : ∀ t, AdelicGL.finite K r (p (c t)) = 1)
    (hline : ∀ t : ℝ, (archimedeanGLCoordinates K r
      (AdelicGL.infinite K r (p (c (Multiplicative.ofAdd t)))) : M) = 1 + t • Z)
    (e : E) (t : ℝ) : HasDerivAt (fun s : ℝ => φ (e * c (Multiplicative.ofAdd s)))
      (envelopingDerivative p (gen Z) φ (e * c (Multiplicative.ofAdd t))) t := by
  let e' := e * c (Multiplicative.ofAdd t)
  let y (s : ℝ) := c (Multiplicative.ofAdd (s - t))
  let a (s : ℝ) := AdelicGL.infinite K r (p (y s))
  have hy : Tendsto y (𝓝 t) (𝓝 1) := by
    have hc : Continuous y := c.continuous.comp (continuous_id.sub continuous_const)
    simpa [y, ContinuousAt, sub_self] using hc.continuousAt (x := t)
  obtain ⟨f, hf⟩ := hf e'
  have hpure (s : ℝ) : p (y s) = AdelicGL.ofInfinite K r (a s) := by
    rw [← AdelicGL.pair_projections K r (p (y s)), show AdelicGL.finite K r (p (y s)) = 1 from hfin _]
    rfl
  have hsample : (fun s : ℝ => φ (e * c (Multiplicative.ofAdd s))) =ᶠ[𝓝 t]
      (fun s : ℝ => coordinateExtension K r f (1 + (s - t) • Z)) := by
    filter_upwards [hy.eventually hf] with s hs
    have hm : e' * y s = e * c (Multiplicative.ofAdd s) := by
      dsimp [e', y]
      rw [mul_assoc, ← map_mul]
      congr 2
      change t + (s - t) = s
      abel
    rw [← hm, hs (a s) (hpure s), ← hline (s - t), ArchimedeanGL.coordinateExtension_apply,
      ContinuousMulEquiv.symm_apply_apply]
  have hcurve : HasDerivAt (fun s : ℝ => 1 + (s - t) • Z) Z t := by
    simpa only [one_smul] using (((hasDerivAt_id' (x := t)).sub_const t).smul_const Z).const_add (1 : M)
  have hext := ((coordinateExtension_contDiffAt K r f 1).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hext.comp_hasDerivAt_of_eq t hcurve (by simp)
  rw [envelopingDerivative_eq_of_slice hp _ hf]
  change HasDerivAt _ ((ArchimedeanGL.envelopingAction K r
    (ArchimedeanGL.envelopingGenerator K r
      (ArchimedeanGL.complexify K r ((realLieAlgebraToMatrix K r).symm Z))) f).val 1) t
  rw [ArchimedeanGL.envelopingAction_real_generator_apply]
  apply HasDerivAt.congr_of_eventuallyEq _ hsample
  simpa only [Function.comp_def, map_one, Units.val_one, LinearEquiv.apply_symm_apply, one_mul]
    using hcomp

omit [IsTopologicalGroup E] in
private theorem exists_norm_envelopingDerivative_direction_pow_mul_le (hp : IsOpenMap p)
    (hf : IsArchimedeanSmooth p φ) {d : ℕ}
    (hg : ∀ A : EnvelopingAlgebra K r, ∃ C : ℝ, 0 ≤ C ∧
      ∀ e, ‖envelopingDerivative p A φ e‖ ≤ C * height (p e) ^ d) (n : ℕ)
    (A : EnvelopingAlgebra K r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : M) e,
      ‖envelopingDerivative p ((gen Z) ^ n * A) φ e‖ ≤ C * ‖Z‖ ^ n * height (p e) ^ d := by
  classical
  let b := Module.finBasis ℝ M
  induction n generalizing A with
  | zero =>
    obtain ⟨C, hC, hbound⟩ := hg A
    exact ⟨C, hC, fun _ e => by simpa only [pow_zero, one_mul, mul_one] using hbound e⟩
  | succ n ih =>
    choose C hC hbound using fun i => ih (gen (b i) * A)
    let c i := (b.coord i).toContinuousLinearMap
    refine ⟨∑ i, ‖c i‖ * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hC i)), ?_⟩
    intro Z e
    obtain ⟨f, hf⟩ := hf e
    have hexpand : (gen Z) ^ n.succ * A =
        ∑ i, c i Z • ((gen Z) ^ n * (gen (b i) * A)) := by
      have heq : gen Z = ∑ i, c i Z • gen (b i) := by
        change gen Z = ∑ i, b.repr Z i • gen (b i)
        simpa only [map_sum, map_smul] using congrArg gen (b.sum_repr Z).symm
      calc
        _ = (gen Z) ^ n * (gen Z * A) := by rw [pow_succ, mul_assoc]
        _ = (gen Z) ^ n * ((∑ i, c i Z • gen (b i)) * A) :=
          congrArg (fun D => (gen Z) ^ n * (D * A)) heq
        _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    have heval : envelopingDerivative p ((gen Z) ^ n.succ * A) φ e =
        ∑ i, c i Z • envelopingDerivative p ((gen Z) ^ n * (gen (b i) * A)) φ e := by
      simp only [envelopingDerivative_eq_of_slice hp _ hf]
      rw [hexpand]
      simp only [map_sum, AlgHom.map_smul_of_tower, LinearMap.sum_apply,
        LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Finset.sum_apply, Pi.smul_apply]
    rw [heval]
    calc
      _ ≤ ∑ i, ‖c i Z • envelopingDerivative p ((gen Z) ^ n * (gen (b i) * A)) φ e‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, (‖c i‖ * C i) * (‖Z‖ ^ n.succ * height (p e) ^ d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        calc
          _ ≤ (‖c i‖ * ‖Z‖) * (C i * ‖Z‖ ^ n * height (p e) ^ d) :=
            mul_le_mul ((c i).le_opNorm Z) (hbound i Z e) (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_succ]; ring
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- Uniform moderate growth bounds differences along lifted affine archimedean lines.
The order of the difference gives the same power of the matrix direction's norm. -/
theorem exists_norm_lifted_archimedeanLine_difference_le (hr : 0 < r) (hp : IsOpenMap p)
    (hf : IsArchimedeanSmooth p φ) (hg : HasUniformModerateGrowth p φ) :
    ∃ d : ℕ, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Multiplicative ℝ →ₜ* E) (Z : M)
        (_ : ∀ t, AdelicGL.finite K r (p (c t)) = 1)
        (_ : ∀ t : ℝ, (archimedeanGLCoordinates K r
          (AdelicGL.infinite K r (p (c (Multiplicative.ofAdd t)))) : M) = 1 + t • Z)
        (e : E) (H : ℝ) (_ : ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
          height (p (e * c (Multiplicative.ofAdd t))) ≤ H),
        ‖iteratedTranslationDifference n (fun j => φ (e * c (Multiplicative.ofAdd (j : ℝ))))‖ ≤
          C * ‖Z‖ ^ n * H ^ d := by
  obtain ⟨d, hg⟩ := hg
  refine ⟨d, fun n => ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_norm_envelopingDerivative_direction_pow_mul_le hp hf hg n 1
  refine ⟨C, hC, fun c Z hfin hline e H hH => ?_⟩
  let f (j : ℕ) (t : ℝ) := envelopingDerivative p ((gen Z) ^ j) φ (e * c (Multiplicative.ofAdd t))
  have hder (j : ℕ) (t : ℝ) : HasDerivAt (f j) (f (j + 1) t) t := by
    simpa only [f, pow_succ', envelopingDerivative_mul hp hf] using
      hasDerivAt_of_lifted_archimedeanLine hp (hf.envelopingDerivative hp ((gen Z) ^ j))
        c Z hfin hline e t
  have hone (x : E) : envelopingDerivative p 1 φ x = φ x := by
    obtain ⟨g, hg⟩ := hf x
    rw [envelopingDerivative_eq_of_slice hp _ hg, ArchimedeanGL.envelopingAction_one]
    have h := mem_of_mem_nhds hg 1 (by simp)
    simpa only [mul_one] using h.symm
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (0 + (n : ℝ))) :
      ‖f n t‖ ≤ C * ‖Z‖ ^ n * H ^ d := by
    have h := hH t (by simpa only [zero_add] using ht)
    simpa only [f, mul_one] using (hbound Z _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (AdelicMatrixHeight.one_le_height K r hr _)) h d)
        (by positivity : 0 ≤ C * ‖Z‖ ^ n))
  simpa only [f, zero_add, pow_zero, hone] using
    norm_iteratedTranslationDifference_le f hder n 0 (C * ‖Z‖ ^ n * H ^ d) hb

end Langlands.Covering.GenuineAutomorphic

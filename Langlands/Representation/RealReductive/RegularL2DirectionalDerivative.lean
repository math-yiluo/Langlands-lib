import Langlands.Analysis.L2BochnerRepresentative
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.Unitary.CompactIsotypicCompleteness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Strong right derivatives of square-integrable functions -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set Langlands.Analysis
open scoped Topology

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [R1Space G]
  (R : RealReductiveGroup 𝔸 G)

local instance regularDerivativeNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance regularDerivativeNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SigmaFinite μ]
  [μ.IsMulRightInvariant] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- If a square-integrable function has a continuous, square-integrable right derivative
along an exponential orbit, that derivative is also the strong derivative in \(L^2\). -/
def RegularL2DirectionalDerivativeStatement : Prop :=
  have := ‹IsLocallyFiniteMeasure μ›;
  have := ‹μ.InnerRegularCompactLTTop›;
  have := ‹SigmaFinite μ›;
  have := ‹R1Space G›;
  ∀ (X : R.lieAlgebra) (f : G → ℂ) (q : C(G, ℂ))
    (hf : MemLp f 2 μ) (hq : MemLp q 2 μ),
      (∀ g, HasDerivAt (fun t : ℝ => f (g * R.exp (t • X))) (q g) 0) →
      HasDerivAt (fun t : ℝ => compactRightRegular μ (R.exp (t • X)) (hf.toLp f)) (hq.toLp q) 0

set_option maxHeartbeats 850000 in
theorem regularL2DirectionalDerivative : RegularL2DirectionalDerivativeStatement R μ := by
  intro X f q hf hq hder
  let γ (t : ℝ) := R.exp (t • X)
  let F (t : ℝ) := compactRightRegular μ (γ t) (hf.toLp f)
  let Q (t : ℝ) := compactRightRegular μ (γ t) (hq.toLp q)
  have hγ : Continuous γ := R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hγ₀ : γ 0 = 1 := by simp [γ, R.exp_zero]
  have hQc : Continuous Q := (continuous_compactRightRegular_apply μ (hq.toLp q)).comp hγ
  have hshift (g : G) (s : ℝ) :
      HasDerivAt (fun t => f (g * γ t)) (q (g * γ s)) s := by
    have h₀ : HasDerivAt (fun t : ℝ => f ((g * γ s) * γ t)) (q (g * γ s)) (s - s) := by
      simpa only [sub_self] using hder (g * γ s)
    have h := h₀.comp_sub_const s s
    have he (t : ℝ) : g * γ t = (g * γ s) * γ (t - s) := by
      have hts : s + (t - s) = t := by abel
      change g * R.exp (t • X) = (g * R.exp (s • X)) * R.exp ((t - s) • X)
      rw [mul_assoc, ← R.exp_add_smul, hts]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg f (he t))
  have hrep {p : G → ℂ} (hp : MemLp p 2 μ) (s : ℝ) :
      (compactRightRegular μ (γ s) (hp.toLp p) : G → ℂ) =ᵐ[μ] fun g => p (g * γ s) :=
    (Lp.coeFn_compMeasurePreserving (hp.toLp p) (measurePreserving_mul_right μ (γ s))).trans
      ((measurePreserving_mul_right μ (γ s)).quasiMeasurePreserving.ae_eq_comp hp.coeFn_toLp)
  have hintegral (s t : ℝ) :
      ((∫ r in Ioc s t, Q r : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ]
        fun g => ∫ r in Ioc s t, q (g * γ r) := by
    refine coeFn_integral_l2_ae_eq (ν := volume.restrict (Ioc s t))
      (f := fun p : ℝ × G => q (p.2 * γ p.1)) (hQc.intervalIntegrable s t).1 ?_ ?_
    · exact (q.continuous.comp (continuous_snd.mul (hγ.comp continuous_fst))).aestronglyMeasurable
    · exact Eventually.of_forall (hrep hq)
  have hFTC (t : ℝ) : F t - hf.toLp f = ∫ s in 0..t, Q s := by
    apply Lp.ext
    change ((F t - hf.toLp f : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ]
      ((∫ s in Ioc 0 t, Q s) - ∫ s in Ioc t 0, Q s : Lp ℂ 2 μ)
    filter_upwards [Lp.coeFn_sub (F t) (hf.toLp f), hrep hf t, hf.coeFn_toLp,
      Lp.coeFn_sub (∫ s in Ioc 0 t, Q s) (∫ s in Ioc t 0, Q s),
      hintegral 0 t, hintegral t 0] with g hsub₁ hFt hf₀ hsub₂ hup hdown
    rw [hsub₁, hsub₂]
    change F t g - hf.toLp f g =
      (∫ s in Ioc 0 t, Q s : Lp ℂ 2 μ) g - (∫ s in Ioc t 0, Q s : Lp ℂ 2 μ) g
    change F t g = f (g * γ t) at hFt
    rw [hFt, hf₀, hup, hdown]
    change f (g * γ t) - f g = ∫ s in 0..t, q (g * γ s)
    have hqg : Continuous fun s : ℝ => q (g * γ s) :=
      q.continuous.comp (continuous_const.mul hγ)
    simpa only [hγ₀, mul_one] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hshift g s) (hqg.intervalIntegrable 0 t)).symm
  have hd := (intervalIntegral.integral_hasDerivAt_right (hQc.intervalIntegrable 0 0)
    hQc.aestronglyMeasurable.stronglyMeasurableAtFilter hQc.continuousAt).add_const (hf.toLp f)
  have hval : Q 0 = hq.toLp q := by
    change compactRightRegular μ (γ 0) _ = _
    rw [hγ₀, map_one, Module.End.one_apply]
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t => sub_eq_iff_eq_add.mp (hFTC t))

end Langlands.RealReductive.RealReductiveGroup

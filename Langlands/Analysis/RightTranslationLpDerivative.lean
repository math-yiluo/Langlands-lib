import Langlands.Representation.Unitary.CompactIsotypicCompleteness

/-! # Derivatives of right translates in `L²` along one-parameter subgroups -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [SFinite μ] [μ.IsMulRightInvariant]

/-- The weak form of the fundamental theorem of calculus for right translates of a square
integrable function whose translates along a one-parameter subgroup have continuous derivatives
that are again square integrable. -/
theorem inner_compactRightRegular_sub_eq_intervalIntegral
    (γ : ℝ → G) (hγ : Continuous γ) (hγ0 : γ 0 = 1) {a a' : G → ℂ} (ha' : Continuous a')
    (haL : MemLp a 2 μ) (ha'L : MemLp a' 2 μ)
    (hder : ∀ (g : G) (s : ℝ), HasDerivAt (fun t : ℝ => a (g * γ t)) (a' (g * γ s)) s)
    (φ : Lp ℂ 2 μ) (t : ℝ) :
    ⟪φ, compactRightRegular μ (γ t) (haL.toLp a) - haL.toLp a⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪φ, compactRightRegular μ (γ s) (ha'L.toLp a')⟫_ℂ := by
  -- Pointwise representatives of the translates.
  have hrep (b : G → ℂ) (hbL : MemLp b 2 μ) (s : ℝ) :
      (compactRightRegular μ (γ s) (hbL.toLp b) : G → ℂ) =ᵐ[μ] fun g => b (g * γ s) := by
    rw [compactRightRegular_apply]
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    exact (measurePreserving_mul_right μ (γ s)).quasiMeasurePreserving.ae_eq_comp
      hbL.coeFn_toLp
  -- The left side as an integral.
  have hleft : ⟪φ, compactRightRegular μ (γ t) (haL.toLp a) - haL.toLp a⟫_ℂ =
      ∫ g, ⟪φ g, a (g * γ t) - a g⟫_ℂ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (compactRightRegular μ (γ t) (haL.toLp a)) (haL.toLp a),
      hrep a haL t, haL.coeFn_toLp] with g h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  -- Pointwise fundamental theorem of calculus.
  have hftc (g : G) : a (g * γ t) - a g = ∫ s in (0 : ℝ)..t, a' (g * γ s) := by
    have hcont : Continuous fun s : ℝ => a' (g * γ s) :=
      ha'.comp (continuous_const.mul hγ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder g s)
      (hcont.intervalIntegrable _ _)]
    rw [hγ0, mul_one]
  -- Joint measurability of the integrand.
  have hjoint : Continuous fun p : ℝ × G => a' (p.2 * γ p.1) :=
    ha'.comp (continuous_snd.mul (hγ.comp continuous_fst))
  let F : ℝ → G → ℂ := fun s g => ⟪φ g, a' (g * γ s)⟫_ℂ
  have hFmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 t)).prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × G => (φ : G → ℂ) p.2)
        ((volume.restrict (Set.uIoc 0 t)).prod μ) :=
      (Lp.aestronglyMeasurable φ).comp_snd
    have h2 : AEStronglyMeasurable (fun p : ℝ × G => a' (p.2 * γ p.1))
        ((volume.restrict (Set.uIoc 0 t)).prod μ) :=
      hjoint.aestronglyMeasurable
    exact h1.inner h2
  -- Fibrewise integrals are bounded independently of `s`.
  have hfiber (s : ℝ) :
      Integrable (F s) μ ∧
        ∫ g, ‖F s g‖ ∂μ ≤ (‖φ‖ ^ 2 + ‖ha'L.toLp a'‖ ^ 2) / 2 := by
    set ψ := compactRightRegular μ (γ s) (ha'L.toLp a')
    have hψ : (ψ : G → ℂ) =ᵐ[μ] fun g => a' (g * γ s) := hrep a' ha'L s
    have hFae : F s =ᵐ[μ] fun g => ⟪φ g, ψ g⟫_ℂ := by
      filter_upwards [hψ] with g hg
      simp only [F, hg]
    have hint : Integrable (F s) μ := (L2.integrable_inner (𝕜 := ℂ) φ ψ).congr hFae.symm
    refine ⟨hint, ?_⟩
    have hφ2 : Integrable (fun g => ‖(φ : G → ℂ) g‖ ^ 2) μ := by
      have := L2.integrable_inner (𝕜 := ℂ) φ φ
      refine (this.norm).congr (Eventually.of_forall fun g => ?_)
      simp [inner_self_eq_norm_sq_to_K]
    have hψ2 : Integrable (fun g => ‖(ψ : G → ℂ) g‖ ^ 2) μ := by
      have := L2.integrable_inner (𝕜 := ℂ) ψ ψ
      refine (this.norm).congr (Eventually.of_forall fun g => ?_)
      simp [inner_self_eq_norm_sq_to_K]
    have hnormψ : ‖ψ‖ = ‖ha'L.toLp a'‖ := norm_compactRightRegular_apply μ (γ s) _
    have hsq (f : Lp ℂ 2 μ) : ∫ g, ‖(f : G → ℂ) g‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
      have h := L2.inner_def (𝕜 := ℂ) f f
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
      have h' : ((‖f‖ ^ 2 : ℝ) : ℂ) = ∫ g, ((‖(f : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        rw [Complex.ofReal_pow]
        convert h using 1
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp [inner_self_eq_norm_sq_to_K]
      rw [integral_complex_ofReal] at h'
      exact_mod_cast h'.symm
    calc ∫ g, ‖F s g‖ ∂μ
        = ∫ g, ‖⟪(φ : G → ℂ) g, (ψ : G → ℂ) g⟫_ℂ‖ ∂μ :=
          integral_congr_ae (hFae.mono fun g hg => by simp only at hg ⊢; rw [hg])
      _ ≤ ∫ g, (‖(φ : G → ℂ) g‖ ^ 2 + ‖(ψ : G → ℂ) g‖ ^ 2) / 2 ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _)
            ((hφ2.add hψ2).div_const 2) (Eventually.of_forall fun g => ?_)
          have h1 := norm_inner_le_norm (𝕜 := ℂ) ((φ : G → ℂ) g) ((ψ : G → ℂ) g)
          dsimp only
          nlinarith [sq_nonneg (‖(φ : G → ℂ) g‖ - ‖(ψ : G → ℂ) g‖)]
      _ = (‖φ‖ ^ 2 + ‖ha'L.toLp a'‖ ^ 2) / 2 := by
          rw [integral_div, integral_add hφ2 hψ2, hsq, hsq, hnormψ]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    isFiniteMeasure_restrict.2
      ((measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 t)).prod μ) := by
    rw [integrable_prod_iff hFmeas]
    refine ⟨Eventually.of_forall fun s => (hfiber s).1, ?_⟩
    refine Integrable.mono' (integrable_const ((‖φ‖ ^ 2 + ‖ha'L.toLp a'‖ ^ 2) / 2))
      hFmeas.norm.integral_prod_right' (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    exact (hfiber s).2
  -- Assemble.
  rw [hleft]
  have hswap := intervalIntegral_integral_swap hprod
  simp only [F] at hswap
  have hstep (g : G) : ⟪(φ : G → ℂ) g, a (g * γ t) - a g⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪(φ : G → ℂ) g, a' (g * γ s)⟫_ℂ := by
    have hcont : Continuous fun s : ℝ => a' (g * γ s) := ha'.comp (continuous_const.mul hγ)
    have hcomm := (innerSL ℂ ((φ : G → ℂ) g)).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 t)
    simp only [innerSL_apply_apply] at hcomm
    rw [hftc g, ← hcomm]
  calc ∫ g, ⟪φ g, a (g * γ t) - a g⟫_ℂ ∂μ
      = ∫ g, (∫ s in (0 : ℝ)..t, ⟪φ g, a' (g * γ s)⟫_ℂ) ∂μ :=
        integral_congr_ae (Eventually.of_forall hstep)
    _ = ∫ s in (0 : ℝ)..t, ∫ g, ⟪φ g, a' (g * γ s)⟫_ℂ ∂μ := hswap.symm
    _ = ∫ s in (0 : ℝ)..t, ⟪φ, compactRightRegular μ (γ s) (ha'L.toLp a')⟫_ℂ := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hrep a' ha'L s] with g hg
        rw [hg]

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- Right translates of a square integrable function along a one-parameter subgroup are
differentiable at `0` in `L²`, with derivative the class of the pointwise derivative, provided
the pointwise derivative is continuous and square integrable. -/
theorem hasDerivAt_compactRightRegular_oneParameter
    (γ : ℝ → G) (hγ : Continuous γ) (hγ0 : γ 0 = 1) {a a' : G → ℂ} (ha' : Continuous a')
    (haL : MemLp a 2 μ) (ha'L : MemLp a' 2 μ)
    (hder : ∀ (g : G) (s : ℝ), HasDerivAt (fun t : ℝ => a (g * γ t)) (a' (g * γ s)) s) :
    HasDerivAt (fun t : ℝ => compactRightRegular μ (γ t) (haL.toLp a)) (ha'L.toLp a') 0 := by
  let D : ℝ → Lp ℂ 2 μ := fun s => compactRightRegular μ (γ s) (ha'L.toLp a')
  have hD : Continuous D := (continuous_compactRightRegular_apply μ (ha'L.toLp a')).comp hγ
  have hEq (t : ℝ) : compactRightRegular μ (γ t) (haL.toLp a) =
      haL.toLp a + ∫ s in (0 : ℝ)..t, D s := by
    rw [← sub_eq_iff_eq_add']
    refine ext_inner_left ℂ fun φ => ?_
    have hcomm := (innerSL ℂ φ).intervalIntegral_comp_comm (hD.intervalIntegrable (μ := volume) 0 t)
    simp only [innerSL_apply_apply] at hcomm
    rw [inner_compactRightRegular_sub_eq_intervalIntegral μ γ hγ hγ0 ha' haL ha'L hder φ t,
      ← hcomm]
  have hD0 : D 0 = ha'L.toLp a' := by
    simp only [D, hγ0, map_one, Module.End.one_apply]
  have hInt : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, D s) (D 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable _ _)
      (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt
  rw [hD0] at hInt
  have h := hInt.const_add (haL.toLp a)
  exact h.congr_of_eventuallyEq (Eventually.of_forall hEq)

end Langlands.Analysis

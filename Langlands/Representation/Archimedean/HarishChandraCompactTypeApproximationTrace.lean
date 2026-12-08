import Langlands.Analysis.TraceClassFiniteRankApproximation
import Langlands.Representation.Archimedean.HarishChandraCompactFiniteTestTrace

/-! # Trace class from quantitative approximation in finite left types -/

noncomputable section

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff InnerProductSpace Manifold Matrix

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

/-- Quantitative approximation of a smooth test by tests in finite left types.
The relevant dimensions are those of the spaces of intertwiners into the
Hilbert representation. -/
def HasQuantitativeLeftTypeApproximation (f : ManifoldTestFunction I G) : Prop :=
  ∃ (d : ℕ) (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
    ∃ (m : ℕ → ℕ) (τ : ∀ n, K →* Matrix (Fin (m n)) (Fin (m n)) ℂ)
      (F : ∀ n, (Fin (m n) → ℂ) →ₗ[ℂ] ManifoldTestFunction I G)
      (u : ∀ n, Fin (m n) → ℂ),
      (∀ n, Continuous (τ n)) ∧
      (∀ n (k : K) (w : Fin (m n) → ℂ),
        F n (τ n k *ᵥ w) = leftTranslateManifoldTest I (k : G) (F n w)) ∧
      (∀ n, (Module.finrank ℂ (intertwiners π.action K (m n) (τ n)) : ℝ) ≤
        B * ((n : ℝ) + 1) ^ d) ∧
      (∀ n, (∫ g, ‖(f : G → ℂ) g - (F n (u n) : G → ℂ) g‖ ∂μ) ≤
        C / ((n : ℝ) + 1) ^ (d + 2))

/-- For a test in a finite left type, the rank of the integrated operator is
at most the dimension of the associated space of intertwiners. -/
theorem finrank_range_integratedAction_le_of_leftType {d : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (F : (Fin d → ℂ) →ₗ[ℂ] ManifoldTestFunction I G)
    (hF : ∀ (k : K) (w : Fin d → ℂ),
      F (τ k *ᵥ w) = leftTranslateManifoldTest I (k : G) (F w))
    (u : Fin d → ℂ) :
    Module.finrank ℂ (π.integratedAction I μ (F u)).toLinearMap.range ≤
      Module.finrank ℂ (intertwiners π.action K d τ) := by
  let ev : intertwiners π.action K d τ →ₗ[ℂ] π.Space :=
    { toFun := fun T => T.val u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℂ (intertwiners π.action K d τ) := π.admissible d τ hτ
  suffices h : (π.integratedAction I μ (F u)).toLinearMap.range ≤ ev.range from
    (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le ev)
  rintro _ ⟨v, rfl⟩
  let atV : (π.Space →L[ℂ] π.Space) →ₗ[ℂ] π.Space :=
    { toFun := fun A => A v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T := atV.comp ((π.integratedActionLinear I μ).comp F)
  refine ⟨⟨T, fun k w => ?_⟩, rfl⟩
  change π.integratedAction I μ (F (τ k *ᵥ w)) v =
    π.action (k : G) (π.integratedAction I μ (F w) v)
  simp only [hF, integratedAction_leftTranslate, ContinuousLinearMap.comp_apply]

/-- The operator norm of the difference of integrated tests is bounded by the
Haar integral of the absolute difference. -/
theorem norm_integratedAction_sub_le (f h : ManifoldTestFunction I G) :
    ‖π.integratedAction I μ f - π.integratedAction I μ h‖ ≤
      ∫ g, ‖(f : G → ℂ) g - (h : G → ℂ) g‖ ∂μ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have hnorm (g : G) (v : π.Space) : ‖π.action g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action g v), π.unitary g v v,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ) v]
  exact TemperedComponent.norm_testOp_sub_le (μ := μ) π.action π.continuous_action hnorm _ _
    ⟨f.contMDiff.continuous.measurable,
      f.contMDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport,
      f.hasCompactSupport⟩
    ⟨h.contMDiff.continuous.measurable,
      h.contMDiff.continuous.bounded_above_of_compact_support h.hasCompactSupport,
      h.hasCompactSupport⟩

/-- Quantitative approximation in finite left types yields a trace-class
integrated operator. -/
theorem isTraceClass_integratedAction_of_quantitativeLeftTypeApproximation
    (f : ManifoldTestFunction I G) (h : π.HasQuantitativeLeftTypeApproximation I μ f) :
    IsTraceClass (π.integratedAction I μ f) := by
  obtain ⟨d, B, C, hB, hC, m, τ, F, u, hτ, hF, hrank, herror⟩ := h
  let R (n : ℕ) := π.integratedAction I μ (F n (u n))
  apply traceClassFiniteRankApproximation π.Space (π.integratedAction I μ f) R d B C hB hC
  · intro n
    exact π.finiteDimensional_range_integratedAction_of_leftType I μ (τ n) (F n) (hF n)
      (hτ n) (u n)
  · intro n
    have hle := π.finrank_range_integratedAction_le_of_leftType I μ (τ n) (hτ n) (F n)
      (hF n) (u n)
    exact (Nat.cast_le.mpr hle).trans (hrank n)
  · intro n
    exact (π.norm_integratedAction_sub_le I μ f (F n (u n))).trans (herror n)

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

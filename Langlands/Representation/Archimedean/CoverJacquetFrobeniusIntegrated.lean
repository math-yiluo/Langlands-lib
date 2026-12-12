import Langlands.Representation.Archimedean.CoverMinimalSchwartzIntegratedAction
import Langlands.Representation.Archimedean.HarishChandraTemperedCharacterDensity

/-! # Integrated Schwartz action on a unitary Hilbert representation -/

set_option autoImplicit false

noncomputable section

open Filter Function Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* G} (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))

private theorem norm_smul_hilbertOrbit (w : π.Space) (c : ℂ) (g : E) :
    ‖c • π.action g w‖ = ‖w‖ * ‖c‖ := by
  have h : ‖π.action g w‖ = ‖w‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [norm_smul, h, mul_comm]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)

local notation "S" => CoverSchwartzSpace R p μ

/-- A Schwartz test times a unitary Hilbert orbit is Bochner integrable. -/
theorem integrable_coverSchwartzHilbertOrbit (w : π.Space) (f : S) :
    Integrable (fun g : E => f.val g • π.action g w) μ := by
  have hOrbit : Continuous (fun g : E => π.action g w) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hMeas : AEStronglyMeasurable (fun g : E => f.val g • π.action g w) μ :=
    ((ParabolicPair.continuous_coverSchwartzValue p μ f).smul hOrbit).aestronglyMeasurable
  have h := (ParabolicPair.coverSchwartzWeightedNorm_integrable_and_eq p μ f 0).1
  have hNorm : Integrable (fun g : E => ‖w‖ * ‖f.val g‖) μ := by
    simpa only [pow_zero, one_mul] using h.const_mul ‖w‖
  exact hNorm.mono' hMeas (Eventually.of_forall fun g =>
    (norm_smul_hilbertOrbit π w (f.val g) g).le)

/-- Integrating a fixed unitary Hilbert orbit is continuous on the Schwartz
space by the unweighted zeroth derivative coordinate. -/
def coverSchwartzHilbertIntegral (w : π.Space) : S →L[ℂ] π.Space := by
  let I : S →ₗ[ℂ] π.Space :=
    { toFun := fun f => ∫ g : E, f.val g • π.action g w ∂μ
      map_add' := fun f f' => by
        simpa only [Submodule.coe_add, Pi.add_apply, add_smul] using
          integral_add (integrable_coverSchwartzHilbertOrbit π μ w f)
            (integrable_coverSchwartzHilbertOrbit π μ w f')
      map_smul' := fun c f => by
        change (∫ g, (c * f.val g) • π.action g w ∂μ) =
          c • ∫ g, f.val g • π.action g w ∂μ
        simp only [mul_smul, integral_smul] }
  let L := coverSchwartzDerivativeCLM R p μ [] 0
  have hBound (f : S) : ‖I f‖ ≤ ‖w‖ * ‖L f‖ := by
    have h := (ParabolicPair.coverSchwartzWeightedNorm_integrable_and_eq p μ f 0).2
    simp only [pow_zero, one_mul] at h
    calc
      ‖I f‖ ≤ ∫ g : E, ‖f.val g • π.action g w‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ = ‖w‖ * ‖L f‖ := by
        simp only [norm_smul_hilbertOrbit, integral_const_mul, h, L]
  refine ⟨I, continuous_of_continuousAt_zero I ?_⟩
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hBound
  simpa only [L.map_zero, norm_zero, mul_zero] using
    ((L.continuous.norm.const_mul ‖w‖).continuousAt (x := (0 : S))).tendsto

@[simp] theorem coverSchwartzHilbertIntegral_apply (w : π.Space) (f : S) :
    coverSchwartzHilbertIntegral π μ w f = ∫ g : E, f.val g • π.action g w ∂μ :=
  rfl

end Langlands.RealReductive.RealReductiveGroup

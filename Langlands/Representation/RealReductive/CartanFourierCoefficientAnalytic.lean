import Langlands.Representation.RealReductive.CartanExtensionIntegrable
import Langlands.Representation.RealReductive.TemperedCharacterWeightIntegrableStatement

/-! # The integrability clauses of the Cartan Fourier coefficient formula -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure RealReductiveGroup Set
open scoped ContDiff ENNReal Manifold

open private zeroExpStructure zeroRangeEquiv from
  Langlands.Representation.RealReductive.Schwartz

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem continuous_of_smooth_zeroGroup {f : R.zeroGroup → ℂ}
    (hf : R.IsSmoothOnZeroGroup f) : Continuous f := by
  let e := zeroRangeEquiv R
  let Z := zeroExpStructure R
  let f' := f ∘ e.symm
  have hCont : Continuous f' := continuous_iff_continuousAt.mpr fun g => by
    let := Z.chartedSpace
    have hg : ContMDiffAt 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, ℂ) ∞ f' g := by
      apply Z.contMDiffAt_iff_expG.mpr
      simpa only [f', Function.comp_apply, map_mul, RealReductiveGroup.zeroGroupExp] using hf (e.symm g)
    exact hg.continuousAt
  have hComp : f' ∘ e = f := by
    funext g
    exact congrArg f (e.symm_apply_apply g)
  rw [← hComp]
  exact hCont.comp e.continuous

/-- Integrability against the spherical weight implies integrability against every
Schwartz function. -/
theorem integrable_schwartz_mul_temperedCharacter (hR : R.IsConnectedRealPoints)
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (χ : R.splitComponent →* ℂˣ) (τ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ)
    (hIrred : τ.IsIrreducible) (hTemp : IsTempered R τ μ) (hχ : HasSplitCharacter R τ χ⁻¹)
    (hΘ : IsRegularCharacterFunction τ χ μ Θ) {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f) : Integrable (fun g => f g * Θ g) μ := by
  obtain ⟨r, hr, hI⟩ := hWeight
    (connectedRealPointsInnerType 𝔸 G R hR) d μ inferInstance τ χ Θ hIrred hTemp hχ hΘ
  let C := (schwartzDerivativeSeminorm d [] [] r f).toReal
  let W (g : R.zeroGroup) := sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)
  have hW (g : R.zeroGroup) : 0 ≤ W g :=
    mul_nonneg (sphericalXi_pos d g).le
      (Real.rpow_nonneg (by linarith [R.cartanLength_nonneg (g : G)]) _)
  have hBound (g : R.zeroGroup) : ‖f g‖ ≤ C * W g :=
    HarishChandraSchwartz.norm_le_of_nu
      (fun x : R.zeroGroup => sphericalXi_pos d (x : G)) (fun x => R.cartanLength_nonneg (x : G))
      (hf.2 [] [] r hr).ne g
  have hΘm : AEStronglyMeasurable Θ μ := by
    have hs := Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_zeroGroup hR μ)
    rw [← hs]
    exact hΘ.1.aestronglyMeasurable R.isOpen_regularZeroGroup.measurableSet
  refine (hI.norm.const_mul C).mono' ((continuous_of_smooth_zeroGroup hf.1).aestronglyMeasurable.mul hΘm)
    (Filter.Eventually.of_forall fun g => ?_)
  change ‖f g * Θ g‖ ≤ C * ‖Θ g * (W g : ℂ)‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW g)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right (hBound g) (norm_nonneg (Θ g))

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- Finite Schwartz seminorms for one continuous extension give integrability of
every continuous function agreeing with it on the regular cover. -/
theorem integrable_of_rhoCover_regular_eq (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    {E F : R.rhoCover 𝔥 Φ → ℂ} (hE : Continuous E) (hF : Continuous F)
    (hEq : EqOn E F (R.rhoCoverRegularSet 𝔥 Φ))
    (hDecay : ∀ r : ℝ, 0 ≤ r → R.rhoCoverSchwartzSeminorm 𝔥 Φ univ [] r E < ⊤) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μ : Measure (R.rhoCover 𝔥 Φ)) [μ.IsHaarMeasure], Integrable F μ := by
  have he : E = F := funext fun x =>
    closure_minimal hEq (isClosed_eq hE hF) (dense_rhoCoverRegularSet hR h𝔥 hΦ x)
  subst F
  exact integrable_of_rhoCoverSchwartzSeminorm hR h𝔥 Φ E hE hDecay

end RealReductiveGroup

end Langlands.RealReductive

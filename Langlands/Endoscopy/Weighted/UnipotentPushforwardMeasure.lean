import Langlands.Endoscopy.Weighted.UnipotentBijection
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Pushforward of a Haar measure through a triangular coordinate chart

An abstract form of the change of variables `u ↦ Ad(u⁻¹) Z - Z`: a group `U` with a
coordinate chart `E : V ≃ₜ U` in which left translations are triangular with identity
linear part, and a map `N : U → L` to a vector space which, in the coordinates `E` and a
linear isomorphism `ℓ : V ≃ L`, is triangular with linear part `A`. If the normalizing
sets of the two Haar measures correspond to the same subset of `V`, the image of the
normalized Haar measure of `U` under `N` is `|det A|⁻¹` times the normalized Haar measure
of `L`. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.UnipotentPushforward

open MeasureTheory
open scoped ENNReal

universe u

theorem lintegral_comp_eq_of_chart (hbij : UnipotentBijectionStatement.{u, u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    [LocallyCompactSpace V] [SecondCountableTopology V]
    {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U]
    [BorelSpace U]
    {L : Type*} [AddCommGroup L] [Module F L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [MeasurableSpace L] [BorelSpace L]
    (W : ℕ → Submodule F V) (r : ℕ) (hW0 : W 0 = ⊤) (hWr : W r = ⊥) (hW : Antitone W)
    (E : V ≃ₜ U)
    (htrans : ∀ g : U, ∀ i y, ∀ w ∈ W i,
      E.symm (g * E (y + w)) - E.symm (g * E y) - w ∈ W (i + 1))
    (ℓ : V ≃L[F] L) (N : U → L) (hN : Measurable N) (A : L →ₗ[F] L)
    (hA : ∀ i, ∀ w ∈ W i, ℓ.symm (A (ℓ w)) ∈ W i) (hdet : LinearMap.det A ≠ 0)
    (hNtri : ∀ i y, ∀ w ∈ W i,
      ℓ.symm (N (E (y + w))) - ℓ.symm (N (E y)) - ℓ.symm (A (ℓ w)) ∈ W (i + 1))
    (KU : Set U) (KL : Set L) (hK : E ⁻¹' KU = ℓ ⁻¹' KL)
    (du : Measure U) [du.IsHaarMeasure] (hdu : du KU = 1)
    (dN : Measure L) [dN.IsAddHaarMeasure] (hdN : dN KL = 1)
    (φ : L → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ t, φ (N t) ∂du =
      ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A))⁻¹ *
        ∫⁻ x, φ x ∂dN := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  -- an additive Haar measure on the coordinate space
  let μ : Measure V := Measure.addHaar
  -- `E` transports the topological properties of `V` to `U`
  have : LocallyCompactSpace U := E.symm.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology U := E.symm.isInducing.secondCountableTopology
  -- left translations in coordinates preserve `μ`
  have hTm : ∀ g : U, Measurable fun v => E.symm (g * E v) := fun g =>
    (E.symm.continuous.comp ((continuous_const_mul g).comp E.continuous)).measurable
  have htransμ : ∀ g : U, μ.map (fun v => E.symm (g * E v)) = μ := by
    intro g
    have h := (hbij μ W r hW0 hWr hW LinearMap.id (fun i w hw => hw)
      (fun x y hxy => hxy) _ (hTm g) (fun i y w hw => by simpa using htrans g i y w hw)).2
    rw [h, LinearMap.det_id, map_one, inv_one, ENNReal.ofReal_one, one_smul]
  -- hence `E_* μ` is a left invariant measure on `U`, finite on compact sets
  have hEinv : (μ.map E).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (measurable_const_mul g) E.continuous.measurable]
    have hcomp : (fun x => g * x) ∘ E = E ∘ fun v => E.symm (g * E v) := by
      funext v
      simp
    rw [hcomp, ← Measure.map_map E.continuous.measurable (hTm g), htransμ g]
  have : IsFiniteMeasureOnCompacts (μ.map E) := Measure.IsFiniteMeasureOnCompacts.map μ E
  have hU := Measure.isMulLeftInvariant_eq_smul (μ.map E) du
  set c : NNReal := Measure.haarScalarFactor (μ.map E) du with hc
  -- the additive side
  have : (dN.map ℓ.symm).IsAddHaarMeasure := ℓ.symm.isAddHaarMeasure_map dN
  have hL := Measure.isAddLeftInvariant_eq_smul (dN.map ℓ.symm) μ
  set c' : NNReal := Measure.addHaarScalarFactor (dN.map ℓ.symm) μ with hc'
  -- evaluate both identities on the normalizing sets: `c * c' = 1`
  have hEKU : (μ.map E) KU = μ (ℓ ⁻¹' KL) := by
    rw [← E.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]
    exact congrArg μ hK
  have hℓKL : (dN.map ℓ.symm) (ℓ ⁻¹' KL) = 1 := by
    have e : (ℓ.symm.toHomeomorph.toMeasurableEquiv : L → V) = ℓ.symm := rfl
    rw [← e, MeasurableEquiv.map_apply, ← hdN]
    congr 1
    ext x
    simp
  have hcc' : (c' : ℝ≥0∞) * c = 1 := by
    have h1 : μ (ℓ ⁻¹' KL) = c := by
      rw [← hEKU, hU, Measure.smul_apply, hdu, ENNReal.smul_def, smul_eq_mul, mul_one]
    rw [← h1, ← hℓKL, hL, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  -- the map `N` in coordinates
  let Φ : V → V := fun v => ℓ.symm (N (E v))
  have hΦm : Measurable Φ :=
    ℓ.symm.continuous.measurable.comp (hN.comp E.continuous.measurable)
  let AV : V →ₗ[F] V :=
    (ℓ.symm.toLinearEquiv : L →ₗ[F] V) ∘ₗ A ∘ₗ (ℓ.symm.toLinearEquiv.symm : V →ₗ[F] L)
  have hAV : ∀ w, AV w = ℓ.symm (A (ℓ w)) := fun w => rfl
  have hdetAV : LinearMap.det AV = LinearMap.det A := LinearMap.det_conj A _
  have hAVinj : Function.Injective AV := by
    have hu : IsUnit AV := (LinearMap.isUnit_iff_isUnit_det AV).2
      (by rw [hdetAV]; exact isUnit_iff_ne_zero.2 hdet)
    exact (Module.End.isUnit_iff AV).1 hu |>.1
  have hΦ := (hbij μ W r hW0 hWr hW AV (fun i w hw => by rw [hAV]; exact hA i w hw) hAVinj Φ hΦm
    (fun i y w hw => by rw [hAV]; exact hNtri i y w hw)).2
  rw [hdetAV] at hΦ
  set a : ℝ≥0∞ :=
    ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A))⁻¹) with ha
  -- the integral against `du`, pulled back through `E`
  have hφN : Measurable fun t => φ (N t) := hφ.comp hN
  have hφℓ : Measurable fun v => φ (ℓ v) := hφ.comp ℓ.continuous.measurable
  have hleft : (c : ℝ≥0∞) * ∫⁻ t, φ (N t) ∂du = a * ∫⁻ v, φ (ℓ v) ∂μ := by
    have e1 : (c : ℝ≥0∞) * ∫⁻ t, φ (N t) ∂du = ∫⁻ t, φ (N t) ∂(μ.map E) := by
      rw [hU, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    rw [e1, lintegral_map hφN E.continuous.measurable]
    have e2 : (fun v => φ (N (E v))) = fun v => φ (ℓ (Φ v)) := by
      funext v
      simp [Φ]
    rw [e2, ← lintegral_map hφℓ hΦm, hΦ, lintegral_smul_measure, smul_eq_mul]
  -- the integral against `dN`, pulled back through `ℓ`
  have hright : ∫⁻ x, φ x ∂dN = c' * ∫⁻ v, φ (ℓ v) ∂μ := by
    have e1 : dN = (dN.map ℓ.symm).map ℓ := by
      rw [Measure.map_map ℓ.continuous.measurable ℓ.symm.continuous.measurable]
      have : (ℓ ∘ ℓ.symm : L → L) = id := by
        funext x
        simp
      rw [this, Measure.map_id]
    rw [e1, hL, Measure.map_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      lintegral_map hφ ℓ.continuous.measurable]
    exact ℓ.continuous.measurable.aemeasurable
  rw [hright]
  calc ∫⁻ t, φ (N t) ∂du = (c' * c) * ∫⁻ t, φ (N t) ∂du := by rw [hcc', one_mul]
    _ = c' * (a * ∫⁻ v, φ (ℓ v) ∂μ) := by rw [mul_assoc, hleft]
    _ = _ := mul_left_comm _ _ _

end Langlands.Endoscopy.Weighted.UnipotentPushforward

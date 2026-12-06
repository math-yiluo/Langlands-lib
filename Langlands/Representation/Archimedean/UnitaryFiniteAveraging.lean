import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Averaging finite-dimensional unitary compact actions -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open MeasureTheory TopologicalSpace

variable {W E : Type*} [AddCommGroup W] [Module ℂ W]

section Norm

variable (E) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- A norm on a finite-dimensional complex space transported from a finite
coordinate basis. -/
abbrev coordinateNormedAddCommGroup : NormedAddCommGroup E :=
  NormedAddCommGroup.induced E (Fin (Module.finrank ℂ E) → ℂ)
    (Module.finBasis ℂ E).equivFun.toLinearMap.toAddMonoidHom
    (Module.finBasis ℂ E).equivFun.injective

/-- The complex normed-space structure for `coordinateNormedAddCommGroup`. -/
abbrev coordinateNormedSpace :
    letI := coordinateNormedAddCommGroup E
    NormedSpace ℂ E :=
  NormedSpace.induced ℂ E (Fin (Module.finrank ℂ E) → ℂ) (Module.finBasis ℂ E).equivFun

end Norm

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Scalar coefficients detect continuity of a map into a finite-dimensional
complex normed space. -/
theorem continuous_of_continuous_coeff {T : Type*} [TopologicalSpace T] {f : T → E}
    (hf : ∀ ℓ : E →ₗ[ℂ] ℂ, Continuous fun t => ℓ (f t)) :
    Continuous f := by
  let b := Module.finBasis ℂ E
  have h : Continuous fun t : T => b.equivFun (f t) :=
    continuous_pi fun i => hf (b.coord i)
  have h' := b.equivFun.symm.toLinearMap.toContinuousLinearMap.continuous.comp h
  change Continuous (fun t => b.equivFun.symm (b.equivFun (f t))) at h'
  simpa only [LinearEquiv.symm_apply_apply] using h'

variable {n : ℕ}

local notation "K" => Matrix.unitaryGroup (Fin n) ℂ

open UnitaryFinitePolynomial

/-- Haar measure on the compact unitary group normalized at the whole group. -/
abbrev unitaryProbabilityHaar : Measure K :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts K)

theorem unitaryProbabilityHaar_univ : (unitaryProbabilityHaar (n := n)) Set.univ = 1 :=
  Measure.haarMeasure_self

variable (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [μ.IsHaarMeasure]
  (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) W)
  (τ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) E)
  (hρ : ∀ (v : W) (ℓ : W →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
  (hτ : ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k v))

private local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

include hτ in
private theorem continuous_varying_unitary_action {e : K → E} (he : Continuous e) :
    Continuous fun k => τ k (e k) := by
  let b := Module.finBasis ℂ E
  have h (k : K) : τ k (e k) = ∑ i, b.coord i (e k) • τ k (b i) := by
    conv_lhs => rw [← b.sum_repr (e k)]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).toContinuousLinearMap.continuous.comp he).smul
      (continuous_of_continuous_coeff (hτ (b i)))

include hρ hτ in
private theorem integrable_average_integrand (s : W →ₗ[ℂ] E) (v : W) :
    Integrable (fun k => τ k (s (ρ k⁻¹ v))) μ := by
  apply integrable_of_continuous
  apply continuous_varying_unitary_action τ hτ
  apply continuous_of_continuous_coeff
  intro ℓ
  exact (hρ v (ℓ.comp s)).comp continuous_inv

/-- Average the translates of a linear map between two compact representations. -/
def unitaryAverage (s : W →ₗ[ℂ] E) : W →ₗ[ℂ] E where
  toFun v := ∫ k, τ k (s (ρ k⁻¹ v)) ∂μ
  map_add' v w := by
    simp only [map_add]
    exact integral_add (integrable_average_integrand μ ρ τ hρ hτ s v)
      (integrable_average_integrand μ ρ τ hρ hτ s w)
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact integral_smul c _

@[simp] theorem unitaryAverage_apply (s : W →ₗ[ℂ] E) (v : W) :
    unitaryAverage μ ρ τ hρ hτ s v = ∫ k, τ k (s (ρ k⁻¹ v)) ∂μ := rfl

theorem unitaryAverage_coeff (s : W →ₗ[ℂ] E) (v : W) (ℓ : E →ₗ[ℂ] ℂ) :
    ℓ (unitaryAverage μ ρ τ hρ hτ s v) = ∫ k, ℓ (τ k (s (ρ k⁻¹ v))) ∂μ :=
  (ℓ.toContinuousLinearMap.integral_comp_comm
    (integrable_average_integrand μ ρ τ hρ hτ s v)).symm

theorem unitaryAverage_intertwines (s : W →ₗ[ℂ] E) (k : K) (v : W) :
    unitaryAverage μ ρ τ hρ hτ s (ρ k v) = τ k (unitaryAverage μ ρ τ hρ hτ s v) := by
  have he := (LinearMap.toContinuousLinearMap (τ k)).integral_comp_comm
    (integrable_average_integrand μ ρ τ hρ hτ s v)
  change (∫ m, τ k (τ m (s (ρ m⁻¹ v))) ∂μ) =
    τ k (∫ m, τ m (s (ρ m⁻¹ v)) ∂μ) at he
  rw [unitaryAverage_apply, unitaryAverage_apply, ← he,
    ← integral_mul_left_eq_self (fun m => τ m (s (ρ m⁻¹ (ρ k v)))) k]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun m => by
    change τ (k * m) (s (ρ (k * m)⁻¹ (ρ k v))) = τ k (τ m (s (ρ m⁻¹ v)))
    rw [mul_inv_rev, map_mul τ, Module.End.mul_apply, ← Module.End.mul_apply (ρ (m⁻¹ * k⁻¹)),
      ← map_mul, inv_mul_cancel_right]

theorem unitaryAverage_intertwines_commuting (s : W →ₗ[ℂ] E)
    (A : Module.End ℂ W) (B : Module.End ℂ E)
    (hA : ∀ k v, ρ k (A v) = A (ρ k v))
    (hB : ∀ k v, τ k (B v) = B (τ k v))
    (hs : ∀ v, s (A v) = B (s v)) (v : W) :
    unitaryAverage μ ρ τ hρ hτ s (A v) = B (unitaryAverage μ ρ τ hρ hτ s v) := by
  have he := (LinearMap.toContinuousLinearMap B).integral_comp_comm
    (integrable_average_integrand μ ρ τ hρ hτ s v)
  change (∫ m, B (τ m (s (ρ m⁻¹ v))) ∂μ) = B (∫ m, τ m (s (ρ m⁻¹ v)) ∂μ) at he
  rw [unitaryAverage_apply, unitaryAverage_apply, ← he]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    change τ k (s (ρ k⁻¹ (A v))) = B (τ k (s (ρ k⁻¹ v)))
    rw [hA, hs, hB])

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- Averaging a linear section of an equivariant quotient gives an
equivariant section when the measure has total mass one. -/
theorem unitaryAverage_section (hμ : μ Set.univ = 1) (p : E →ₗ[ℂ] F)
    (ps : Representation ℂ K F) (hp : ∀ k v, p (τ k v) = ps k (p v))
    (s : F →ₗ[ℂ] E) (hs : ∀ v, p (s v) = v)
    (hc : ∀ (v : F) (ℓ : F →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ps k v)) (v : F) :
    p (unitaryAverage μ ps τ hc hτ s v) = v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub]
  apply sub_eq_zero.mpr
  change (ℓ.comp p) (unitaryAverage μ ps τ hc hτ s v) = ℓ v
  rw [unitaryAverage_coeff]
  simp only [LinearMap.comp_apply, hp, hs, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Module.End.one_apply, integral_const, Measure.real, hμ, ENNReal.toReal_one, one_smul]

end Langlands.Archimedean

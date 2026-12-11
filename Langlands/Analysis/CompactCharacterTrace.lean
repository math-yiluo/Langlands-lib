import Langlands.Analysis.CompactCharacterTraceStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The trace of a character integral on a compact group: proof

This file proves `Langlands.Analysis.CompactCharacterTraceStatement`. For a compact group `K`
with Haar probability measure `μ`, a jointly continuous representation `π` of `K` on a Hilbert
space `H` and a continuous matrix representation `τ` of `K` on `ℂ^d` with finite-dimensional
space of intertwiners `I = Hom_K(τ, π)`, the operator `T x = ∫ tr τ(k⁻¹) • π(k) x dk` is
bounded, trace class and has trace `dim I`.

* `avg g y = ∫ π(k) g(τ(k⁻¹) y) dk` averages a linear map `g : ℂ^d → H` into an intertwiner
  (`avg_mem`) and fixes the intertwiners (`avg_eq_self`).
* With `C_a x = (y ↦ y_a • x)` and the standard basis `e_a`,
  `T x = ∑_a (avg (C_a x)) e_a` (`charIntegral_eq_sum`), so the range of `T` lies in the
  finite-dimensional space `W` spanned by the values of intertwiners.
* On `W`, `T = ∑_a u_a ∘ v_a` with `u_a S = S e_a : I → W` and `v_a w = avg (C_a w) : W → I`;
  cycling the trace gives `tr(T|W) = tr(∑_a v_a ∘ u_a) = tr(id_I) = dim I`.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

namespace Langlands.Analysis

namespace CompactCharacterTrace

open Matrix

section Integrable

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

end Integrable

section Coordinates

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The standard basis vector `e_a` of `ℂ^d`, in the form used by
`LinearMap.pi_apply_eq_sum_univ`. -/
def basisVec {d : ℕ} (a : Fin d) : Fin d → ℂ := fun j => if a = j then 1 else 0

/-- `C_a x = (y ↦ y_a • x)`. -/
def coordSmul {d : ℕ} (a : Fin d) : E →ₗ[ℂ] (Fin d → ℂ) →ₗ[ℂ] E :=
  LinearMap.smulRightₗ (LinearMap.proj a)

@[simp] theorem coordSmul_apply {d : ℕ} (a : Fin d) (x : E) (y : Fin d → ℂ) :
    coordSmul a x y = y a • x := rfl

/-- `∑_a C_a (S e_a) = S`. -/
theorem sum_coordSmul {d : ℕ} (S : (Fin d → ℂ) →ₗ[ℂ] E) :
    ∑ a, coordSmul a (S (basisVec a)) = S := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ S y, LinearMap.sum_apply]
  rfl

end Coordinates

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (π : K →* (H →L[ℂ] H))
variable {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

theorem continuous_avg_integrand (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (g : (Fin d → ℂ) →ₗ[ℂ] H) (y : Fin d → ℂ) :
    Continuous fun k => π k (g (τ k⁻¹ *ᵥ y)) :=
  hπ.comp (continuous_id.prodMk ((LinearMap.continuous_of_finiteDimensional g).comp
    ((hτ.comp continuous_inv).matrix_mulVec continuous_const)))

theorem continuous_charIntegrand (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (x : H) :
    Continuous fun k => (τ k⁻¹).trace • π k x :=
  (hτ.comp continuous_inv).matrix_trace.smul (hπ.comp (continuous_id.prodMk continuous_const))

/-- The space `W` spanned by the values `S e_a` of the intertwiners `S : ℂ^d → H`. -/
def valueSpace : Submodule ℂ H :=
  ⨆ a : Fin d, LinearMap.range
    (LinearMap.applyₗ (R := ℂ) (basisVec a) ∘ₗ (intertwinersOf π d τ).subtype)

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem apply_mem_valueSpace (S : intertwinersOf π d τ) (a : Fin d) :
    (S : (Fin d → ℂ) →ₗ[ℂ] H) (basisVec a) ∈ valueSpace π τ :=
  Submodule.mem_iSup_of_mem a ⟨S, rfl⟩

instance finiteDimensional_valueSpace [FiniteDimensional ℂ (intertwinersOf π d τ)] :
    FiniteDimensional ℂ (valueSpace π τ) := by
  unfold valueSpace
  infer_instance

/-- `u_a S = S e_a`, an intertwiner evaluated at the basis vector `e_a`, as a vector of `W`. -/
def evalAt (a : Fin d) : intertwinersOf π d τ →ₗ[ℂ] valueSpace π τ :=
  LinearMap.codRestrict (valueSpace π τ)
    (LinearMap.applyₗ (R := ℂ) (basisVec a) ∘ₗ (intertwinersOf π d τ).subtype)
    fun S => apply_mem_valueSpace π τ S a

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
  [IsProbabilityMeasure μ] [CompleteSpace H]

/-- `avg g y = ∫ π(k) g(τ(k⁻¹) y) dk`. -/
def avg (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (g : (Fin d → ℂ) →ₗ[ℂ] H) : (Fin d → ℂ) →ₗ[ℂ] H where
  toFun y := ∫ k, π k (g (τ k⁻¹ *ᵥ y)) ∂μ
  map_add' y₁ y₂ := by
    simp only [Matrix.mulVec_add, map_add]
    exact integral_add (integrable_of_continuous μ (continuous_avg_integrand π τ hπ hτ g y₁))
      (integrable_of_continuous μ (continuous_avg_integrand π τ hπ hτ g y₂))
  map_smul' c y := by
    simp only [Matrix.mulVec_smul, map_smul, RingHom.id_apply]
    exact integral_smul c _

omit [CompleteSpace H] in
theorem avg_apply (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (g : (Fin d → ℂ) →ₗ[ℂ] H) (y : Fin d → ℂ) :
    avg π τ μ hπ hτ g y = ∫ k, π k (g (τ k⁻¹ *ᵥ y)) ∂μ := rfl

omit [CompleteSpace H] in
theorem avg_add (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (g₁ g₂ : (Fin d → ℂ) →ₗ[ℂ] H) :
    avg π τ μ hπ hτ (g₁ + g₂) = avg π τ μ hπ hτ g₁ + avg π τ μ hπ hτ g₂ := by
  refine LinearMap.ext fun y => ?_
  simp only [avg_apply, LinearMap.add_apply, map_add]
  exact integral_add (integrable_of_continuous μ (continuous_avg_integrand π τ hπ hτ g₁ y))
    (integrable_of_continuous μ (continuous_avg_integrand π τ hπ hτ g₂ y))

omit [CompleteSpace H] in
theorem avg_smul (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (c : ℂ) (g : (Fin d → ℂ) →ₗ[ℂ] H) :
    avg π τ μ hπ hτ (c • g) = c • avg π τ μ hπ hτ g := by
  refine LinearMap.ext fun y => ?_
  simp only [avg_apply, LinearMap.smul_apply, map_smul]
  exact integral_smul c _

/-- The average of a linear map is an intertwiner. -/
theorem avg_mem [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (g : (Fin d → ℂ) →ₗ[ℂ] H) :
    avg π τ μ hπ hτ g ∈ intertwinersOf π d τ := by
  intro h y
  rw [avg_apply, avg_apply, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_of_continuous μ (continuous_avg_integrand π τ hπ hτ g y)),
    ← integral_mul_left_eq_self (fun k => π k (g (τ k⁻¹ *ᵥ τ h *ᵥ y))) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have h1 : τ (h * k)⁻¹ * τ h = τ k⁻¹ := by
    rw [← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
  simp only [Matrix.mulVec_mulVec, h1, map_mul]
  rfl

/-- The average fixes intertwiners. -/
theorem avg_eq_self (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    {g : (Fin d → ℂ) →ₗ[ℂ] H} (hg : g ∈ intertwinersOf π d τ) :
    avg π τ μ hπ hτ g = g := by
  refine LinearMap.ext fun y => ?_
  rw [avg_apply]
  have hk : ∀ k, π k (g (τ k⁻¹ *ᵥ y)) = g y := fun k => by
    rw [← hg k, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  simp only [hk]
  rw [integral_const]
  simp

/-- The average as a linear map into the intertwiners. -/
def avgI [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) : ((Fin d → ℂ) →ₗ[ℂ] H) →ₗ[ℂ] intertwinersOf π d τ where
  toFun g := ⟨avg π τ μ hπ hτ g, avg_mem π τ μ hπ hτ g⟩
  map_add' g₁ g₂ := Subtype.ext (avg_add π τ μ hπ hτ g₁ g₂)
  map_smul' c g := Subtype.ext (avg_smul π τ μ hπ hτ c g)

@[simp] theorem coe_avgI [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (g : (Fin d → ℂ) →ₗ[ℂ] H) :
    ((avgI π τ μ hπ hτ g : intertwinersOf π d τ) : (Fin d → ℂ) →ₗ[ℂ] H) =
      avg π τ μ hπ hτ g := rfl

/-- The character integral `T x = ∫ tr τ(k⁻¹) • π(k) x dk` as a linear map. -/
def charIntegralₗ (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ) :
    H →ₗ[ℂ] H where
  toFun x := ∫ k, (τ k⁻¹).trace • π k x ∂μ
  map_add' x₁ x₂ := by
    simp only [map_add, smul_add]
    exact integral_add (integrable_of_continuous μ (continuous_charIntegrand π τ hπ hτ x₁))
      (integrable_of_continuous μ (continuous_charIntegrand π τ hπ hτ x₂))
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    simp_rw [smul_comm _ c]
    exact integral_smul c _

/-- The character integral is bounded. -/
def charIntegral (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ) :
    H →L[ℂ] H := by
  refine (charIntegralₗ π τ μ hπ hτ).mkContinuousOfExistsBound ?_
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun k : K => π k) fun x => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hπ.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
    exact ⟨C, fun k => hC k (Set.mem_univ k)⟩
  obtain ⟨Ct, hCt⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hτ.comp continuous_inv).matrix_trace.continuousOn
  refine ⟨Ct * B, fun x => ?_⟩
  change ‖∫ k, (τ k⁻¹).trace • π k x ∂μ‖ ≤ _
  refine (norm_integral_le_of_norm_le_const (C := Ct * B * ‖x‖)
    (Filter.Eventually.of_forall fun k => ?_)).trans (by simp)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul (hCt k (Set.mem_univ k)) ((π k).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg x))) (norm_nonneg _)
    ((norm_nonneg _).trans (hCt k (Set.mem_univ k)))

theorem charIntegral_apply (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (x : H) : charIntegral π τ μ hπ hτ x = ∫ k, (τ k⁻¹).trace • π k x ∂μ := rfl

/-- `T x = ∑_a (avg (C_a x)) e_a`. -/
theorem charIntegral_eq_sum (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ)
    (x : H) :
    charIntegral π τ μ hπ hτ x = ∑ a, avg π τ μ hπ hτ (coordSmul a x) (basisVec a) := by
  rw [charIntegral_apply]
  simp only [avg_apply, coordSmul_apply, map_smul]
  rw [← integral_finsetSum Finset.univ (f := fun a k => (τ k⁻¹ *ᵥ basisVec a) a • π k x)
    fun a _ => integrable_of_continuous μ
    ((continuous_apply a).comp ((hτ.comp continuous_inv).matrix_mulVec continuous_const)
      |>.smul (hπ.comp (continuous_id.prodMk continuous_const)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [Matrix.trace, Matrix.diag, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [Matrix.mulVec, dotProduct, basisVec]

/-- The range of the character integral lies in `W`. -/
theorem charIntegral_mem [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (x : H) : charIntegral π τ μ hπ hτ x ∈ valueSpace π τ := by
  rw [charIntegral_eq_sum]
  exact Submodule.sum_mem _ fun a _ =>
    apply_mem_valueSpace π τ (avgI π τ μ hπ hτ (coordSmul a x)) a

/-- `v_a w = avg (C_a w)`, as a linear map from `W` to the intertwiners. -/
def avgAt [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) (a : Fin d) : valueSpace π τ →ₗ[ℂ] intertwinersOf π d τ :=
  avgI π τ μ hπ hτ ∘ₗ coordSmul a ∘ₗ (valueSpace π τ).subtype

/-- On `W` the character integral is `∑_a u_a ∘ v_a`. -/
theorem charIntegral_restrict [μ.IsMulLeftInvariant]
    (hπ : Continuous fun p : K × H => π p.1 p.2) (hτ : Continuous τ) (w : valueSpace π τ) :
    charIntegral π τ μ hπ hτ w =
      ((∑ a, evalAt π τ a ∘ₗ avgAt π τ μ hπ hτ a) w : H) := by
  rw [charIntegral_eq_sum, LinearMap.sum_apply, Submodule.coe_sum]
  rfl

/-- The trace of the character integral on `W` is the dimension of the intertwiners. -/
theorem trace_restrict [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    (hτ : Continuous τ) [FiniteDimensional ℂ (intertwinersOf π d τ)] :
    LinearMap.trace ℂ (valueSpace π τ) (∑ a, evalAt π τ a ∘ₗ avgAt π τ μ hπ hτ a) =
      (Module.finrank ℂ (intertwinersOf π d τ) : ℂ) := by
  rw [map_sum]
  simp_rw [LinearMap.trace_comp_comm' (avgAt π τ μ hπ hτ _) (evalAt π τ _)]
  rw [← map_sum]
  have hid : ∑ a, avgAt π τ μ hπ hτ a ∘ₗ evalAt π τ a = LinearMap.id := by
    refine LinearMap.ext fun S => ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    change ∑ a, avgI π τ μ hπ hτ (coordSmul a ((S : (Fin d → ℂ) →ₗ[ℂ] H) (basisVec a))) = S
    rw [← map_sum, sum_coordSmul]
    exact Subtype.ext (avg_eq_self π τ μ hπ hτ S.2)
  rw [hid, LinearMap.trace_id]

end CompactCharacterTrace

/-- An operator whose range lies in a finite-dimensional subspace is trace class. -/
theorem isTraceClass_of_range_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (W : Submodule ℂ E) [FiniteDimensional ℂ W] (X : E →L[ℂ] E)
    (hX : ∀ x, X x ∈ W) : IsTraceClass X := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  let X₀ : E →L[ℂ] W := X.codRestrict W hX
  have h := isTraceClass_sandwich (ContinuousLinearMap.id ℂ W) W.subtypeL X₀
    (isTraceClass_of_finiteDimensional _)
  have heq : (W.subtypeL.comp (ContinuousLinearMap.id ℂ W)).comp X₀ = X := by
    ext1 x
    rfl
  exact heq ▸ h

universe uK uH

open CompactCharacterTrace in
/-- **The trace of a character integral on a compact group.** -/
theorem compactCharacterTrace : CompactCharacterTraceStatement.{uK, uH} := by
  intro K _ _ _ _ _ _ μ _ _ H _ _ _ π hπ d τ hτ hI
  have hTC := isTraceClass_of_range_le (valueSpace π τ) (charIntegral π τ μ hπ hτ)
    (charIntegral_mem π τ μ hπ hτ)
  refine ⟨charIntegral π τ μ hπ hτ, hTC, ?_, fun x =>
    ⟨integrable_of_continuous μ (continuous_charIntegrand π τ hπ hτ x), rfl⟩⟩
  rw [Langlands.TraceFormula.IsotypicTrace.operatorTrace_eq_trace_of_range
    (charIntegral π τ μ hπ hτ) hTC LinearMap.id (fun _ _ h => h) (valueSpace π τ)
    (∑ a, evalAt π τ a ∘ₗ avgAt π τ μ hπ hτ a)
    (fun x => by rw [Submodule.map_id]; exact charIntegral_mem π τ μ hπ hτ x)
    (fun w => charIntegral_restrict π τ μ hπ hτ w)]
  exact trace_restrict π τ μ hπ hτ

end Langlands.Analysis

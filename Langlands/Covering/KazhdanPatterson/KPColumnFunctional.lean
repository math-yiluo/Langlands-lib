import Langlands.Covering.KazhdanPatterson.KPColumnDifferenceSupport
import Langlands.Covering.KazhdanPatterson.KPColumnFourierBound

/-! # Fourier functionals from column differences -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter
open scoped Topology

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
  (μ : Measure (Fin (m+1) → F)) [μ.IsAddHaarMeasure] (χ : AddChar (Fin (m+1) → F) ℂ)

/-- The integral is used on vectors with compactly supported column coefficient. -/
def columnIntegral (v : V) : ℂ :=
  ∫ c, χ (-c) * ℓ (ρ (C.shift c) v) ∂μ

omit [IsTopologicalGroup E] in
theorem columnIntegral_shift (d : Fin (m+1) → F) (v : V) :
    columnIntegral C ρ ℓ μ χ (ρ (C.shift d) v) = χ d * columnIntegral C ρ ℓ μ χ v := by
  unfold columnIntegral
  rw [← integral_add_right_eq_self (μ := μ) (fun c => χ (-c) * ℓ (ρ (C.shift c) v)) d,
    ← integral_const_mul]
  congr 1
  funext c
  rw [C.shift_add, map_mul, Module.End.mul_apply, ← mul_assoc, ← AddChar.map_add_eq_mul]
  simp [neg_add_rev]

variable (hρ : IsSmooth ρ) (hℓ : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v)
  (hχ : Continuous χ)

include hρ hℓ hχ in
theorem columnDifference_integrable (d : Fin (m+1) → F) (v : V) :
    Integrable (fun c => χ (-c) * ℓ (ρ (C.shift c) (ρ (C.shift d) v - v))) μ := by
  have := GeneralLocalField.secondCountableTopology F
  have hs := kpColumnDifferenceSupport F m E V C ρ ℓ hρ hℓ 1 d v
  rw [map_one, Module.End.one_apply] at hs
  exact ((hχ.comp continuous_neg).mul hs.1.continuous).integrable_of_hasCompactSupport hs.2.mul_left

/-- The Fourier coefficient of the difference by a fixed column. -/
def columnDifferenceForm (hρ : IsSmooth ρ) (hℓ : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v)
    (hχ : Continuous χ) (d : Fin (m+1) → F) : Module.Dual ℂ V where
  toFun v := columnIntegral C ρ ℓ μ χ (ρ (C.shift d) v - v)
  map_add' v w := by
    unfold columnIntegral
    rw [map_add, add_sub_add_comm]
    simp_rw [map_add, mul_add]
    exact integral_add (columnDifference_integrable C ρ ℓ μ χ hρ hℓ hχ d v)
      (columnDifference_integrable C ρ ℓ μ χ hρ hℓ hχ d w)
  map_smul' a v := by
    unfold columnIntegral
    rw [map_smul, ← smul_sub]
    simp_rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm (χ _)]
    exact integral_const_mul _ _

include hρ hℓ hχ in
theorem columnDifferenceForm_shift (a d : Fin (m+1) → F) (v : V) :
    columnDifferenceForm C ρ ℓ μ χ hρ hℓ hχ d (ρ (C.shift a) v) =
      χ a * columnDifferenceForm C ρ ℓ μ χ hρ hℓ hχ d v := by
  change columnIntegral C ρ ℓ μ χ (ρ (C.shift d) (ρ (C.shift a) v) - ρ (C.shift a) v) =
    χ a * columnIntegral C ρ ℓ μ χ (ρ (C.shift d) v - v)
  rw [← columnIntegral_shift, map_sub, ← Module.End.mul_apply, ← map_mul, ← C.shift_add,
    add_comm, C.shift_add, map_mul, Module.End.mul_apply]

/-- A nontrivial continuous character determines a unique functional by the
Fourier coefficients of all column differences. -/
def KPColumnFunctionalStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
    (μ : Measure (Fin (m+1) → F)) [μ.IsAddHaarMeasure] (χ : AddChar (Fin (m+1) → F) ℂ),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) → Continuous χ → χ ≠ 1 →
    ∃! L : Module.Dual ℂ V, (∀ a v, L (ρ (C.shift a) v) = χ a * L v) ∧
      ∀ d v, columnIntegral C ρ ℓ μ χ (ρ (C.shift d) v - v) = (χ d - 1) * L v

theorem kpColumnFunctional : KPColumnFunctionalStatement := by
  intro F _ _ _ _ _ _ m E _ _ _ V _ _ C ρ ℓ μ _ χ hρ hℓ hχ hne
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 1 := by
    by_contra! h
    exact hne (AddChar.ext _ _ fun a => h a)
  have h0 := sub_ne_zero.mpr ha
  let J := columnDifferenceForm C ρ ℓ μ χ hρ hℓ hχ
  have he (a d) (v : V) : J d (ρ (C.shift a) v - v) = (χ a - 1) * J d v := by
    rw [map_sub, sub_mul, one_mul, columnDifferenceForm_shift]
  let L : Module.Dual ℂ V := (χ a - 1)⁻¹ • J a
  have hL (v) : (χ a - 1) * L v = J a v := by
    change (χ a - 1) * ((χ a - 1)⁻¹ * J a v) = _
    rw [mul_inv_cancel_left₀ h0]
  refine ⟨L, ⟨?_,?_⟩, ?_⟩
  · intro d v
    apply mul_left_cancel₀ h0
    rw [hL, mul_left_comm, hL, columnDifferenceForm_shift]
  · intro d v
    change J d v = _
    apply mul_left_cancel₀ h0
    rw [← he, mul_left_comm, hL, ← he]
    change columnIntegral C ρ ℓ μ χ _ = columnIntegral C ρ ℓ μ χ _
    congr 1
    rw [map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, ← C.shift_add,
      add_comm, C.shift_add, map_mul, Module.End.mul_apply]
    abel
  · intro L' hL'
    ext v
    apply mul_left_cancel₀ h0
    rw [hL, ← hL'.2]
    rfl

end Langlands.KazhdanPatterson.MirabolicRank

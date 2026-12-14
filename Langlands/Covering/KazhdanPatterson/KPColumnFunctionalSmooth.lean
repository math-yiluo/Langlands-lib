import Langlands.Covering.KazhdanPatterson.KPColumnFunctionalNonzero
import Langlands.AllField.LocalField.SmoothCharacterNormProof

/-! # Smoothness of the standard column functional on the smaller mirabolic -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear.Mirabolic ValuativeRel
open AllField.RankinSelberg.AdjacentDoubleIntegral (integral_mulVec)
open scoped _root_.Topology Matrix

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- The determinant has valuation one in a neighborhood of the identity. -/
theorem eventually_det_unit (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    ∀ᶠ A : GeneralLinear n F in 𝓝 1, valuation F A.val.det = 1 := by
  have hc : Continuous (fun A : GeneralLinear n F => A.val.det) := Units.continuous_val.matrix_det
  have ht : Tendsto (fun A : GeneralLinear n F => A.val.det) (𝓝 1) (𝓝 1) := by
    simpa using hc.tendsto 1
  have hv := (valuation F).locally_const ((valuation F).ne_zero_iff.mpr one_ne_zero)
  simpa only [map_one] using ht.eventually hv

variable (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)
  (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup E] in
theorem Cover.linearPart_predecessor (g : C.predecessorSubgroup) :
    C.linearPart g.val = (C.predecessor.proj g).val := by
  change projection (C.proj g.val) = _
  rw [← C.successor_predecessor_proj, projection_successor]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup E] in
theorem Cover.lastCharacter_predecessor (g : C.predecessorSubgroup) (d : Fin (m+1) → F) :
    lastCharacter ψ m ((C.linearPart g.val).val *ᵥ d) = lastCharacter ψ m d := by
  have hr := (RankinSelberg.mem_mirabolic_iff_lastRow _).mp (C.predecessor.proj g).property
  rw [C.linearPart_predecessor]
  change ψ.complex (RankinSelberg.lastRow (C.predecessor.proj g).val ⬝ᵥ d) = _
  rw [hr]
  change ψ.complex (((1 : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ d) (Fin.last m)) = _
  rw [Matrix.one_mulVec]; rfl

omit [IsTopologicalGroup E] in
theorem columnIntegral_translate (g : E) (hfix : ∀ v, ℓ (ρ g v) = ℓ v)
    (hu : valuation F (C.linearPart g).val.det = 1)
    (χ θ : AddChar (Fin (m+1) → F) ℂ)
    (hχ : ∀ c, χ ((C.linearPart g).val *ᵥ c) = θ c) (v : V) :
    columnIntegral C ρ ℓ (rowMeasure ν (m+1)) χ (ρ g v) =
      columnIntegral C ρ ℓ (rowMeasure ν (m+1)) θ v := by
  let f := fun c => χ (-c) * ℓ (ρ (C.shift c) (ρ g v))
  have he (c) : f ((C.linearPart g).val *ᵥ c) = θ (-c) * ℓ (ρ (C.shift c) v) := by
    unfold f
    rw [← Matrix.mulVec_neg, hχ, ← C.shift_action, hfix]
  have h := integral_mulVec F ν (C.linearPart g) f
  have hdet := ((⟨⟩ : LocalFieldData F).normalizedAbs_eq_one_iff_valuation_eq_one
    (C.linearPart g).val.det).mpr hu
  simp_rw [he] at h
  rw [hdet, inv_one, one_smul] at h
  exact h.symm

/-- The functional given by the column difference formula is smooth on the
preimage of the standard smaller mirabolic. -/
def KPColumnFunctionalSmoothStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ L : Module.Dual ℂ V)
    (ν : AdditiveHaarMeasure F) (ψ : UnitaryAdditiveCharacter F),
    (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    (∀ d v, columnIntegral C ρ ℓ (rowMeasure ν (m+1)) (lastCharacter ψ m)
      (ρ (C.shift d) v - v) = (lastCharacter ψ m d - 1) * L v) →
    ∀ᶠ g in 𝓝 (1 : C.predecessorSubgroup), ∀ v, L (ρ g.val v) = L v

theorem kpColumnFunctionalSmooth : KPColumnFunctionalSmoothStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ L ν ψ hℓ hJ
  obtain ⟨d,hd⟩ : ∃ d, lastCharacter ψ m d ≠ 1 := by
    by_contra! h
    exact lastCharacter_ne_one ψ m (AddChar.ext _ _ h)
  have ht : Tendsto (fun g : C.predecessorSubgroup => C.linearPart g.val) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun g : C.predecessorSubgroup => C.linearPart g.val) :=
      continuous_projection.comp (C.continuous_proj.comp continuous_subtype_val)
    simpa using hc.tendsto 1
  have hv : Tendsto (fun g : C.predecessorSubgroup => g.val) (𝓝 1) (𝓝 (1 : E)) :=
    continuous_subtype_val.tendsto _
  filter_upwards [ht.eventually (eventually_det_unit F (m+1)), hv.eventually hℓ] with g hu hfix v
  have he := hJ ((C.linearPart g.val).val *ᵥ d) (ρ g.val v)
  rw [C.lastCharacter_predecessor, ← C.shift_action, ← map_sub,
    columnIntegral_translate C ρ ℓ ν g.val hfix hu _ _ (C.lastCharacter_predecessor ψ g), hJ] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hd) he.symm

end Langlands.KazhdanPatterson.MirabolicRank

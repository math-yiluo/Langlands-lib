import Langlands.Covering.KazhdanPatterson.KPMirabolicRankGeometry
import Langlands.AllField.Representation.Derivative.MirabolicMinusPairingTransferProof

/-! # Compact support of column differences on a covered mirabolic group -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open GeneralLinear.Mirabolic HarmonicAnalysis Filter
open AllField.Derivative.Mirabolic (exists_mulVec_eq_add isCompact_latticeBox)
open scoped Matrix Topology

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V)

/-- The upper right column, written in additive coordinates. -/
abbrev Cover.shift (d : Fin (m+1) → F) : E := C.column (radicalElement d)

section
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup E]

@[simp] theorem Cover.shift_zero : C.shift 0 = 1 := by
  rw [Cover.shift, radicalElement_zero, map_one]

theorem Cover.shift_add (a b : Fin (m+1) → F) : C.shift (a+b) = C.shift a * C.shift b := by
  rw [Cover.shift, radicalElement_add, map_mul]

theorem Cover.shift_conj (g : E) (c : Fin (m+1) → F) :
    g * C.shift c * g⁻¹ = C.shift ((C.linearPart g).val *ᵥ c) := by
  rw [Cover.shift, C.conj_column, radicalCoordinates_element]

theorem Cover.shift_action (g : E) (c : Fin (m+1) → F) (v : V) :
    ρ g (ρ (C.shift c) v) = ρ (C.shift ((C.linearPart g).val *ᵥ c)) (ρ g v) := by
  rw [← C.shift_conj]
  simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

end

omit [IsTopologicalGroup E] in
theorem Cover.continuous_shift : Continuous C.shift :=
  C.continuous_column.comp continuous_radicalElement

omit [IsTopologicalGroup E] in
theorem column_coefficient_locallyConstant (hρ : IsSmooth ρ) (v : V) :
    IsLocallyConstant fun c => ℓ (ρ (C.shift c) v) := by
  obtain ⟨K,hK⟩ := hρ v
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro c
  have hc : Continuous (fun x => C.shift (x - c)) :=
    C.continuous_shift.comp (continuous_id.sub continuous_const)
  have he : ∀ᶠ x in 𝓝 c, C.shift (x - c) ∈ K :=
    (K.isOpen.preimage hc).mem_nhds (by simp)
  filter_upwards [he] with x hx
  have heq : C.shift x = C.shift c * C.shift (x - c) := by rw [← C.shift_add, add_sub_cancel]
  rw [heq, map_mul, Module.End.mul_apply, show ρ (C.shift (x-c)) v = v from hK ⟨_,hx⟩]

/-- Column coefficients of translates of ordinary column differences are test functions. -/
def KPColumnDifferenceSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (C : Cover F (m+1) E) (ρ : Representation ℂ E V) (ℓ : Module.Dual ℂ V),
    IsSmooth ρ → (∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ (ρ g v) = ℓ v) →
    ∀ (x : E) (d : Fin (m+1) → F) (v : V),
      (fun c => ℓ (ρ (C.shift c) (ρ x (ρ (C.shift d) v - v)))) ∈
        schwartzBruhatSubmodule (Fin (m+1) → F)

theorem kpColumnDifferenceSupport : KPColumnDifferenceSupportStatement := by
  intro F _ _ _ _ m E _ _ _ V _ _ C ρ ℓ hρ hℓ x d v
  refine ⟨column_coefficient_locallyConstant C ρ ℓ hρ _, ?_⟩
  obtain ⟨K,hK⟩ := hρ (ρ x v)
  obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp (hℓ.and (K.isOpen.mem_nhds K.one_mem))
  let H := levi ⁻¹' (C.proj '' U)
  have hH : IsOpen H := (C.isOpenMap_proj _ ho).preimage continuous_levi
  have hH1 : 1 ∈ H := ⟨1,h1,by rw [map_one, map_one]⟩
  let T : LocalFieldData F := LocalFieldData.ofInstances F
  obtain ⟨N,hN⟩ := exists_mulVec_eq_add T H hH hH1 ((C.linearPart x).val *ᵥ d)
  have : T2Space F := T.fieldT2
  have hcomp : IsCompact (AllField.Derivative.Mirabolic.latticeBox T (m+1) N : Set (Fin (m+1) → F)) :=
    isCompact_latticeBox T (m+1) N
  apply HasCompactSupport.intro hcomp
  intro c hc
  obtain ⟨a,⟨g,hg,hga⟩,ha⟩ := hN c hc
  have he : C.linearPart g = a := by
    change projection (C.proj g) = a
    rw [hga, projection_levi]
  have hfix : ρ g (ρ x v) = ρ x v := hK ⟨g,(hU hg).2⟩
  have hh := (hU hg).1 (ρ (C.shift c) (ρ x v))
  rw [C.shift_action, he, ha, hfix, C.shift_add, map_mul, Module.End.mul_apply] at hh
  rw [map_sub, C.shift_action, map_sub, map_sub, hh, sub_self]

end Langlands.KazhdanPatterson.MirabolicRank

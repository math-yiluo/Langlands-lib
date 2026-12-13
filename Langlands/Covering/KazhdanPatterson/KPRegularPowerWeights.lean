import Langlands.Covering.KazhdanPatterson.KPRegularPowerBranches
import Mathlib.MeasureTheory.Measure.Real

/-! # Weyl weights on compact open branches of the power map -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Filter MeasureTheory Set _root_.Topology
open scoped NNReal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

private theorem weyl_square (x : GeneralLinear r F) :
    (kpWeylDiscriminantFactor x : ℂ) ^ 2 =
      (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant x) : ℂ) := by
  rw [← Complex.ofReal_pow, kpWeylDiscriminantFactor, Real.sq_sqrt (AbsoluteValue.nonneg _ _)]

private theorem branch_weight (hn : (n : F) ≠ 0) (t : GeneralLinear r F)
    (ht : IsRegularSemisimple (t ^ n)) (m : ℝ) :
    (kpWeylDiscriminantFactor (t ^ n) : ℂ) *
        (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
        (((residueAbsoluteNNReal F (kpPowerLinearTerm n t).det)⁻¹ : ℝ≥0) : ℝ) * m *
        (kpWeylDiscriminantFactor (t ^ n) : ℂ) / (kpWeylDiscriminantFactor t : ℂ) =
      (m : ℂ) * (kpWeylDiscriminantFactor t : ℂ) := by
  let v := LocalField.residueNormalizedAbsoluteValue F
  have h := congrArg (fun z => (v z : ℂ)) (kpRegularPowerJacobian t ht)
  rw [map_mul, map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    ← weyl_square, ← weyl_square] at h
  have hd : (v (kpPowerLinearTerm n t).det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (v.pos (isUnit_det_kpPowerLinearTerm hn ht).ne_zero).ne'
  have ht0 := (kpWeylFactor_regular (kpRegular_of_regular_pow ht)).1
  rw [NNReal.coe_inv, Complex.ofReal_inv]
  change _ * _ * (v (kpPowerLinearTerm n t).det : ℂ)⁻¹ * _ * _ / _ = _
  field_simp
  linear_combination -(m : ℂ) * h

private theorem compact_branch {X ι : Type} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (hc : C ⊆ ⋃ i, U i) (i : ι) :
    IsCompact (C ∩ U i) := by
  have he : C ∩ U i = C \ ⋃ j, ⋃ (_ : j ≠ i), U j := by
    ext x
    constructor
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, ?_⟩
      simp only [mem_iUnion, not_exists]
      exact fun j hji hxj => disjoint_left.mp (hd hji) hxj hxi
    · rintro ⟨hx, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hx)
      by_cases hji : j = i
      · exact ⟨hx, hji ▸ hj⟩
      exact (h (mem_iUnion₂.mpr ⟨j, hji, hj⟩)).elim
  rw [he]
  exact hC.diff (isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j)

/-- Compact open tests near a regular element split into compact open branches
inside prescribed neighborhoods. The weighted volume of each branch contributes
one Weyl factor at its root. -/
def KPRegularPowerWeightsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ}, (n : F) ≠ 0 → ∀ (y : GeneralLinear r F), IsRegularSemisimple y →
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (W : {g : GeneralLinear r F // g ^ n = y} → Set (GeneralLinear r F)),
    (∀ t, W t ∈ 𝓝 t.val) → {g : GeneralLinear r F | g ^ n = y}.Finite ∧
      ∃ V ∈ 𝓝 y, ∀ B : Set (GeneralLinear r F), IsOpen B → IsCompact B → B ⊆ V →
      ∃ D : {g : GeneralLinear r F // g ^ n = y} → Set (GeneralLinear r F),
      ((· ^ n) ⁻¹' B = ⋃ t, D t) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      ∀ t, IsOpen (D t) ∧ IsCompact (D t) ∧ D t ⊆ W t ∧
        (kpWeylDiscriminantFactor y : ℂ) *
          (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          (μ.real (D t) : ℂ) * (kpWeylDiscriminantFactor y : ℂ) /
          (kpWeylDiscriminantFactor t.val : ℂ) =
        (μ.real B : ℂ) * (kpWeylDiscriminantFactor t.val : ℂ)

theorem kpRegularPowerWeights : KPRegularPowerWeightsStatement := by
  intro F _ _ _ _ _ r n hn y hy _ _ μ _ _ W hw
  obtain ⟨hf, V, U, ho, hv, he, hd, hu⟩ := kpRegularPowerBranches hn y hy μ W hw
  have := LocalFieldTopology.t2Space F
  have hr := BaseChange.isOpen_regularSemisimple (F := F) r
  refine ⟨hf, _, inter_mem (ho.mem_nhds hv) (hr.mem_nhds hy), ?_⟩
  intro B hB hBc hsub
  let C := (fun x : GeneralLinear r F => x ^ n) ⁻¹' B
  have hC : IsCompact C := kpRegularPowerCompactness (show n ≠ 0 by rintro rfl; simp at hn)
    B hBc (fun _ hx => (hsub hx).2)
  have hs : C ⊆ ⋃ t, U t := by
    rw [← he]
    exact preimage_mono (hsub.trans inter_subset_left)
  refine ⟨fun t => C ∩ U t, ?_, ?_, ?_⟩
  · rw [← inter_iUnion, inter_eq_left.mpr hs]
  · exact fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
  intro t
  obtain ⟨hot, _, hwt, _, hmap⟩ := hu t
  have hp : Continuous (fun x : GeneralLinear r F => x ^ n) := continuous_id'.pow n
  refine ⟨(hB.preimage hp).inter hot, compact_branch hC U (fun i => (hu i).1) hd hs t,
    inter_subset_right.trans hwt, ?_⟩
  have hμ := congrArg (fun ν : Measure (GeneralLinear r F) => ν.real B) hmap
  rw [map_measureReal_apply hp.measurable hB.measurableSet,
    measureReal_restrict_apply (hB.preimage hp).measurableSet, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply hB.measurableSet, inter_eq_left.mpr (hsub.trans inter_subset_left)] at hμ
  have ht := branch_weight hn t.val (by rw [t.property]; exact hy) (μ.real B)
  rw [t.property] at ht
  rw [show μ.real (C ∩ U t) = _ from hμ, Complex.ofReal_mul, ← mul_assoc]
  exact ht

end Langlands.KazhdanPatterson

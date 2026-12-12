import Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueLimit
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-! # Cancellation of the nonspherical valuation shells

See `KPSphericalShellAveraging.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Set Function ValuativeRel
open GeneralLinear.PositiveSpherical (residueUnit)
open scoped NNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The spherical shell formula holds for an integrable function whose
negative shells of orders not divisible by the degree have a nontrivial unit
covariance. Such a covariance forces the integral of each of these shells to vanish. -/
def KPSphericalShellAveragingStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] : Prop :=
  ∀ (ϖ : Fˣ), FML.ord F (ϖ : F) = 1 →
  ∀ (n : ℕ), 0 < n → ∀ (φ : F → ℂ) (S l : ℂ), Integrable φ μ → ‖l‖ < 1 →
    (∀ x, (0 : WithTop ℤ) ≤ FML.ord F x → φ x = S) →
    (∀ k : ℤ, k < 0 → ¬ (n : ℤ) ∣ k →
      ∃ (a : Fˣ) (b : ℂ), a ∈ FML.unitGroup F ∧ b ≠ 1 ∧
        ∀ x : F, FML.ord F x = (k : WithTop ℤ) → φ (a * x) = b * φ x) →
    (∀ (x : F) (j : ℕ), FML.ord F x = ((-((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      φ x = (((residueUnit F : ℝ≥0) : ℂ) ^ (n * (j + 1)))⁻¹ * l ^ (j + 1) * S) →
    ∫ x, φ x ∂μ = ((μ ((ValuativeRel.valuation F).integer : Set F)).toReal : ℂ) *
      ((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ * l) / (1 - l)) * S

set_option maxHeartbeats 600000 in
/-- Cancel the oscillating shells before applying `integral_eq_of_shell`. -/
theorem kpSphericalShellAveraging : KPSphericalShellAveragingStatement μ := by
  intro ϖ hϖ n hn φ S l hφ hl h0 hcancel hpow
  classical
  let I := {k : ℤ // k < 0 ∧ ¬ (n : ℤ) ∣ k}
  let C (k : I) := {x : F | FML.ord F x = (k.val : WithTop ℤ)}
  let A := ⋃ k, C k
  have hC (k : I) : MeasurableSet (C k) := measurableSet_ordShell (F := F) k.val
  have hA : MeasurableSet A := MeasurableSet.iUnion hC
  have hdis : Pairwise (Disjoint on C) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun x hx hx' => hjk (Subtype.ext ?_)
    exact WithTop.coe_injective (hx.symm.trans hx')
  have hvanish (k : I) : (∫ x in C k, φ x ∂μ) = 0 := by
    obtain ⟨a, b, ha, hb, h⟩ := hcancel k.val k.2.1 k.2.2
    have he (x : F) : a.val * x ∈ C k ↔ x ∈ C k := by
      change FML.ord F (a.val * x) = _ ↔ FML.ord F x = _
      rw [FML.ord_mul, FML.ord_unitGroup F a ha, zero_add]
    have hp (x : F) : (C k).indicator φ (a.val * x) = b * (C k).indicator φ x := by
      by_cases hx : x ∈ C k
      · rw [indicator_of_mem ((he x).mpr hx), indicator_of_mem hx, h x hx]
      · rw [indicator_of_notMem (fun hy => hx ((he x).mp hy)), indicator_of_notMem hx, mul_zero]
    have hscale := integral_comp_mul_left_residueAbs μ a.val a.ne_zero ((C k).indicator φ)
    simp only [LocalField.residueNormalizedAbsoluteValue_unit F a ha, Complex.ofReal_one,
      inv_one, one_mul, hp, integral_const_mul, integral_indicator (hC k)] at hscale
    have hz : (b - 1) * (∫ x in C k, φ x ∂μ) = 0 := by rw [sub_mul, one_mul, hscale, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hb)
  have hIntA : (∫ x in A, φ x ∂μ) = 0 := by
    rw [show A = ⋃ k, C k from rfl, integral_iUnion hC hdis hφ.integrableOn]
    simp only [hvanish, tsum_zero]
  let ψ := Aᶜ.indicator φ
  have hψ0 (x : F) (hx : (0 : WithTop ℤ) ≤ FML.ord F x) : ψ x = S := by
    have hnot : x ∉ A := by
      intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      change FML.ord F x = _ at hk
      rw [hk] at hx
      exact k.2.1.not_ge (by exact_mod_cast hx)
    rw [show ψ x = φ x from indicator_of_mem hnot φ, h0 x hx]
  have hψz (x : F) (e : ℤ) (hx : FML.ord F x = (e : WithTop ℤ))
      (he : e < 0) (hd : ¬ (n : ℤ) ∣ e) : ψ x = 0 := by
    have hxA : x ∈ A := Set.mem_iUnion.mpr ⟨⟨e, he, hd⟩, hx⟩
    exact indicator_of_notMem (Set.notMem_compl_iff.mpr hxA) φ
  have hψp (x : F) (j : ℕ) (hx : FML.ord F x = ((-((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ)) :
      ψ x = (((residueUnit F : ℝ≥0) : ℂ) ^ (n * (j + 1)))⁻¹ * l ^ (j + 1) * S := by
    have hnot : x ∉ A := by
      intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      change FML.ord F x = _ at hk
      have he := WithTop.coe_injective (hx.symm.trans hk)
      apply k.2.2
      refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      rw [← he, Nat.cast_mul, mul_neg]
    rw [show ψ x = φ x from indicator_of_mem hnot φ, hpow x j hx]
  have hsame : ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ := by
    rw [show (∫ x, ψ x ∂μ) = ∫ x in Aᶜ, φ x ∂μ from integral_indicator hA.compl]
    simpa only [hIntA, zero_add] using (integral_add_compl hA hφ).symm
  rw [hsame]
  exact integral_eq_of_shell hϖ μ hn ψ S l hl hψ0 hψz hψp

end Langlands.KazhdanPatterson

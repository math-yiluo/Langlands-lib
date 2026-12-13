import Langlands.Shimura.Unitary.UnitaryCMOrbitalReduction
import Langlands.BaseChange.Unitary.SimilitudeSatakeWeight
import Langlands.Shimura.Unitary.UnitaryExponentWeight

/-! # Weighted chart sums for the product Satake comparison -/
noncomputable section

set_option maxRecDepth 8000
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Hecke.TestFunction

namespace Langlands.Shimura.UnitaryFundamentalLemma
namespace ChartLift

variable {P G : Type*} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    {J K : Subgroup P} {L : Subgroup G} {j : G ≃ₜ* J} {f : LevelHecke.LevelHeckeAlgebra ℚ L}
    (a : ChartLift j K f)

/-- Sum of the Hecke coefficients weighted at representatives in the ambient group. -/
def weightedSum (_a : ChartLift j K f) (W : P → ℂ) : ℂ :=
  ∑ q ∈ f.1.support, (f.1 q : ℂ) * W (j q.out).val

theorem integral_mul_weight [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
    [hJ : J.Normal] (hL : ∀ x, x ∈ L ↔ (j x).val ∈ K) (hKo : IsOpen (K : Set P))
    {μ : Measure P} [μ.IsMulLeftInvariant] (hμ : μ (K : Set P) = 1)
    (W : P → ℂ) (hW : ∀ g k, k ∈ K → W (g * k) = W g) :
    (∫ y, a.ambient y * W y ∂μ) = a.weightedSum W := by
  classical
  let S (q : G ⧸ L) := (fun y => (j q.out).val⁻¹ * y) ⁻¹' (K : Set P)
  let c (q : G ⧸ L) := (f.1 q : ℂ) * W (j q.out).val
  have hm (q) : MeasurableSet (S q) := (hKo.preimage (continuous_const.mul continuous_id)).measurableSet
  have hv (q) : μ (S q) = 1 := (measure_preimage_mul μ _ _).trans hμ
  have value (q) (y) (hy : y ∈ S q) : a.ambient y = (f.1 q : ℂ) ∧ W y = W (j q.out).val := by
    let k : K := ⟨(j q.out).val⁻¹ * y, hy⟩
    have he : (j q.out).val * k.val = y := mul_inv_cancel_left _ _
    rw [← he, hW _ _ k.property, a.extension.spherical.2 k, a.extension.apply_of_mem (j q.out).property]
    refine ⟨(congrFun a.onChart q.out).trans ?_, rfl⟩
    change (f.1 (QuotientGroup.mk q.out) : ℂ) = _
    rw [QuotientGroup.out_eq']
  have cover (y) (hy : a.ambient y ≠ 0) : ∃ q, y ∈ S q := by
    obtain ⟨x,hx⟩ := a.extension.exists_mem_doubleCoset hy
    obtain ⟨b,hb,d,hd,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    let z : J := ⟨b * x.val * b⁻¹, hJ.conj_mem _ x.property b⟩
    let q : G ⧸ L := QuotientGroup.mk (j.symm z)
    have hh := (hL _).mp (show q.out⁻¹ * j.symm z ∈ L from QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
    rw [map_mul, map_inv, j.apply_symm_apply] at hh
    refine ⟨q, ?_⟩
    change (j q.out).val⁻¹ * (b * x.val * d) ∈ K
    convert K.mul_mem hh (K.mul_mem hb hd) using 1
    change (j q.out).val⁻¹ * (b * x.val * d) = ((j q.out).val⁻¹ * (b * x.val * b⁻¹)) * (b * d)
    group
  have point (y) : a.ambient y * W y = ∑ q ∈ f.1.support, (S q).indicator (fun _ => c q) y := by
    by_cases h : a.ambient y = 0
    · rw [h, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro q _
      by_cases hy : y ∈ S q
      · rw [Set.indicator_of_mem hy]
        exact mul_eq_zero_of_left ((value q y hy).1.symm.trans h) _
      exact Set.indicator_of_notMem hy _
    obtain ⟨q,hq⟩ := cover y h
    have hs : q ∈ f.1.support := Finsupp.mem_support_iff.mpr fun hh => h (by
      rw [(value q y hq).1, hh, Rat.cast_zero])
    rw [Finset.sum_eq_single_of_mem q hs, Set.indicator_of_mem hq, (value q y hq).1, (value q y hq).2]
    intro r _ hr
    apply Set.indicator_of_notMem
    intro hy
    apply hr
    rw [← QuotientGroup.out_eq' r, ← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.mpr
    apply (hL _).mpr
    rw [map_mul, map_inv]
    have hh := K.mul_mem (show (j r.out).val⁻¹ * y ∈ K from hy)
      (K.inv_mem (show (j q.out).val⁻¹ * y ∈ K from hq))
    simpa [mul_assoc] using hh
  simp_rw [point]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [integral_indicator (hm q), setIntegral_const, measureReal_def, hv, ENNReal.toReal_one, one_smul]
  intro q _
  exact (integrableOn_const (by rw [hv]; exact ENNReal.one_ne_top)).integrable_indicator (hm q)

end ChartLift

open RelativeProduct
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace scF scL haarF haarL

variable {I : Type*} [Fintype I] [Nonempty I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {U : Subgroup G} {V : Subgroup H} {j : G ≃ₜ* J₀ D} {u : H ≃ₜ* Jₑ D}
    {f : LevelHecke.LevelHeckeAlgebra ℚ U} {φ : LevelHecke.LevelHeckeAlgebra ℚ V}

/-- The two sums on the chart quotients suffice to compare all tensor expansions. -/
theorem tensorIdentity_of_weightedSum (a : ChartLift j (K₀ D) f) (b : ChartLift u (Kₑ D) φ)
    (hj : ∀ x, x ∈ U ↔ (j x).val ∈ K₀ D) (hu : ∀ y, y ∈ V ↔ (u y).val ∈ Kₑ D)
    (hs : ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
      a.weightedSum (productWeight (fun i => (D i).base) χ) =
        b.weightedSum (productWeight (fun i => (D i).upper) (fun i => (D i).normCharacter (χ i)))) :
    TensorIdentity D a.ambient b.ambient := by
  obtain ⟨m, A, ha⟩ := sphericalTensorExpansion (fun i => (D i).base.K.subgroup) a.ambient a.extension.spherical
  obtain ⟨k, B, hb⟩ := sphericalTensorExpansion (fun i => (D i).upper.K.subgroup) b.ambient b.extension.spherical
  refine ⟨m, k, A, B, ha, hb, fun χ => ?_⟩
  have h2 (i) : IsUnit (2 : F i) := IsUnit.mk0 _ two_ne_zero
  have h2' (i) : IsUnit (2 : (D i).extension.L) := by
    have h := (h2 i).map (algebraMap (F i) (D i).extension.L)
    rwa [map_ofNat] at h
  have : (J₀ D).Normal := by unfold J₀; infer_instance
  have : (Jₑ D).Normal := by unfold Jₑ; infer_instance
  let χ' := fun i => (D i).normCharacter (χ i)
  refine (productWeight_integral (fun i => (D i).base) χ h2 A _ ha).symm.trans ?_
  refine Eq.trans ?_ (productWeight_integral (fun i => (D i).upper) χ' h2' B _ hb)
  rw [a.integral_mul_weight hj (isOpen_K₀ D) (volume_K₀ D) _ (productWeight_right _ χ),
    b.integral_mul_weight hu (isOpen_Kₑ D) (volume_Kₑ D) _ (productWeight_right _ χ')]
  exact hs χ

end Langlands.Shimura.UnitaryFundamentalLemma

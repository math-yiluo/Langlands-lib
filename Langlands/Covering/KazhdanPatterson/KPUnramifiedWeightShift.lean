import Langlands.Covering.KazhdanPatterson.KPWeightedUnitShift
import Langlands.ClassFieldTheory.Local.NormExistenceFiniteSupport
import Langlands.ClassFieldTheory.Local.NormExistenceUnramifiedSupport
import Langlands.ClassFieldTheory.Local.NormExistenceClosedSupport
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Global.Factors.GLPoleRegionTransport

/-! # The weighted shift for an unramified character of full order -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open BaseChange CharZeroLocalField ClassFieldTheory.Local JacquetLanglands ValuativeRel
open LocalField LocalClassField Unramified

universe u

/-- The weighted relative unit comparison using a complex character trivial on integral
units and with kernel of index the ambient rank. -/
def KPUnramifiedWeightShift (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Prop :=
  ∀ (m : ℕ) (χ : Kˣ →* ℂˣ), χ.ker.index = m + 1 →
    (∀ y : Kˣ, valuation K (y : K) = 1 → χ y = 1) →
    ∀ {π : 𝒪[K]} (_ : Irreducible π) (k : ℕ) (η : K), valuation K (η - 1) < 1 →
    ∀ g u b : GeneralLinear (m + 1) K,
      u ∈ standardMaximalCompact K (m + 1) → b ∈ standardMaximalCompact K (m + 1) →
      IsRegularSemisimple b → u.val = η • (1 + (π : K) ^ k • b.val) →
      (∀ y : GeneralLinear (m + 1) K, y⁻¹ * b * y ∈ standardMaximalCompact K (m + 1) ↔
        y⁻¹ * g * y ∈ standardMaximalCompact K (m + 1)) →
      (∀ y : GeneralLinear (m + 1) K, y⁻¹ * b * y ∈ standardMaximalCompact K (m + 1) →
        χ (determinant y) = 1) →
      ∀ A B : ℂ, A * ((-1 : ℂ) ^ ((m : ℤ) * k) *
        cyclicInducedSlopeScalingFactor (m + 1) 1 (residueCardinality K) (k * (m + 1))) = B →
      RelativeUnitComparison (standardMaximalCompact K (m + 1)) g u (χ.comp determinant) A B

private theorem circle_model {X : Type*} [CommGroup X] (χ : X →* ℂˣ) [χ.ker.FiniteIndex] :
    ∃ κ : X →* Circle, κ.ker = χ.ker ∧ ∀ x, (κ x : ℂ) = (χ x : ℂ) := by
  have hn (x : X) : ‖(χ x : ℂ)‖ = 1 := by
    have hp : χ x ^ χ.ker.index = 1 := by
      rw [← map_pow]
      exact χ.ker.pow_index_mem x
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Subgroup.FiniteIndex.index_ne_zero
      (H := χ.ker))).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hp, Units.val_one, norm_one]
  let κ : X →* Circle :=
    { toFun := fun x => ⟨(χ x : ℂ), mem_sphere_zero_iff_norm.mpr (hn x)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (congrArg (fun z : ℂˣ => (z : ℂ)) (map_mul χ x y)) }
  refine ⟨κ, ?_, fun _ => rfl⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact ⟨fun h => Units.ext (congrArg (fun z : Circle => (z : ℂ)) h),
    fun h => Subtype.ext (congrArg (fun z : ℂˣ => (z : ℂ)) h)⟩

section Padic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 1000000 in
private theorem padic_shift : KPUnramifiedWeightShift K := by
  intro m χ hidx hunit π hπ k η hη g u b hu hb hr hshift hs hw A B hAB
  let : χ.ker.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [hidx]; exact Nat.succ_ne_zero _)
  have hU : (T).unitSubgroup ≤ χ.ker := fun y hy =>
    hunit y ((Valuation.mem_unitGroup_iff K (valuation K) y).mp hy)
  obtain ⟨κ, heq, hval⟩ := circle_model χ
  have hκ : Continuous κ := by
    apply continuous_of_continuousAt_one κ
    have ha : (fun _ : Kˣ => (1 : Circle)) =ᶠ[nhds 1] κ := by
      filter_upwards [(isOpen_unitSubgroup F (T)).mem_nhds (T).unitSubgroup.one_mem] with a ha
      exact Eq.symm (MonoidHom.mem_ker.mp (heq.symm ▸ hU ha))
    exact continuousAt_const.congr ha
  obtain ⟨M, hgal, he, hdeg, hle⟩ := exists_unramified_normSubgroup_le F χ.ker hU
  let : IsAbelianGalois K M.field := hgal
  let E := M.asPadicField (p := p)
  let := E.algebra
  let : IsScalarTower (Padic p) K E.Carrier := IsScalarTower.of_algebraMap_eq' rfl
  have hker : κ.ker = normSubgroup K M.field := by
    rw [heq]
    exact (Subgroup.eq_of_index_dvd_index hle
      (by rw [normSubgroup_index_eq_finrank F M.field, hdeg])).symm
  exact kpWeightedUnitShift F E he κ hκ hker m (hdeg.trans hidx) hπ k η hη g u b hu hb hr hshift hs
    (fun y hy => MonoidHom.mem_ker.mp (heq.symm ▸ (show determinant y ∈ χ.ker from hw y hy)))
    (χ.comp determinant) (fun y => (hval (determinant y)).symm) A B hAB

end Padic

/-- Transport the comparison to any characteristic-zero nonarchimedean local field. -/
theorem kpUnramifiedWeightShift (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] : KPUnramifiedWeightShift K := by
  let P := CharZeroLocalField.padicField K
  have h : @KPUnramifiedWeightShift P.Carrier P.field P.canonicalTopologicalData.valuativeRel
      P.canonicalTopologicalData.topology P.canonicalTopologicalData.localField := padic_shift P
  have ht : CharZeroLocalField.topologicalData K = P.canonicalTopologicalData :=
    (CharZeroLocalField.topologicalData K).eq_canonicalTopologicalData
  rw [← ht] at h
  exact h

end Langlands.KazhdanPatterson

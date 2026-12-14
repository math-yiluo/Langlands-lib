import Langlands.Covering.KazhdanPatterson.KPUnitHeckeOdd
import Langlands.Covering.KazhdanPatterson.KPStarBlockSign
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof

/-! # The star sign of a split torsion factor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant BlockShape)
open BaseChange LocalField CharZeroLocalField JacquetLanglands ValuativeRel Filter _root_.Polynomial
open TwistedVanDijk (integralGL isOpen_integralGL leviEmbedding_mem_integralGL_iff)
open private exists_distinct_scalars mem_levi_of_distinct from
  Langlands.Covering.KazhdanPatterson.KPSplitTorsionLevi

variable {F : Type} [Field F] [CharZero F] {r n : ℕ}

private theorem split_torsion_blocks {s u : GeneralLinear (r + 1) F}
    (hc : Commute s u) (hs : s.val.charpoly.Splits) {m : ℕ} (hm : 0 < m) (hsm : s ^ m = 1) :
    ∃ (B : BlockShape (r + 1)) (z : Fin B.length → Fˣ) (d : B.Levi F) (k : GeneralLinear (r + 1) F),
      (∀ i, z i ^ m = 1) ∧ k⁻¹ * s * k = B.blockScalar F z ∧ k⁻¹ * u * k = B.leviEmbedding F d := by
  obtain ⟨B, z, hz, hzm, hchar⟩ := exists_distinct_scalars s hs hm hsm
  let t := B.blockScalar F z
  have ht : t ^ m = 1 := by
    rw [show t = B.blockScalar F z from rfl, ← map_pow, show z ^ m = 1 from funext hzm, map_one]
  have hsq := (separable_X_pow_sub_C (1 : F) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero).squarefree
  have hann (a : GeneralLinear (r + 1) F) (ha : a ^ m = 1) : aeval a.val (X ^ m - C (1 : F)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← Units.val_pow_eq_pow_val, ha,
      Units.val_one, sub_self]
  obtain ⟨x, hx⟩ := matrixConj_of_squarefree_annihilator_of_charpoly_eq s.val t.val
    hsq (hann s hsm) (hann t ht) hchar
  have hx' : (x⁻¹)⁻¹ * s * x⁻¹ = t := by rw [inv_inv]; exact Units.ext hx
  have hc' : Commute t ((x⁻¹)⁻¹ * u * x⁻¹) := by
    rw [← hx']
    simpa only [MulAut.conj_apply, inv_inv] using hc.map (MulAut.conj x)
  obtain ⟨d, hd⟩ := mem_levi_of_distinct B z hz _ hc'
  exact ⟨B, z, d, x⁻¹, hzm, hx', hd.symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [CharZero F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpLeviDeterminants_unit (B : BlockShape r) (d : B.Levi F) {m : ℕ} (hm : 0 < m)
    (hd : (B.leviEmbedding F d) ^ m ∈ TwistedVanDijk.integralGL F r) (i : Fin B.length) :
    valuation F (determinant (d i) : F) = 1 := by
  rw [← map_pow, leviEmbedding_mem_integralGL_iff] at hd
  apply (mem_unitGroup_iff_valuation _).mp
  apply mem_unitGroup_of_pow_mem hm.ne'
  rw [← map_pow]
  exact (mem_unitGroup_iff_mem_ringOfIntegers _).mpr (determinant_mem_unitSubgroup _ (hd i))

theorem kpStarSign_levi_of_unit (B : BlockShape r) (d : B.Levi F)
    (h₂ : valuation F (2 : F) = 1) (he : Even n)
    (hr : IsRegularSemisimple ((B.leviEmbedding F d) ^ n))
    (hd : ∀ i, valuation F (determinant (d i) : F) = 1) :
    kpStarSign (B.leviEmbedding F d) = ∏ i, kpStarSign (d i) := by
  rw [kpStarSign_leviEmbedding B d he hr, Finset.prod_eq_one (s := Finset.univ)
    (f := fun p : KPIndexPair B.length => LocalClassField.hilbertSymbol F
      (determinant (d p.1.1)) (determinant (d p.1.2)))
    (fun p _ => hilbertSymbol_eq_one_of_valuation_eq_one h₂ (hd _) (hd _)), mul_one]

private theorem sign_scalar_unit (u : GeneralLinear r F) (z : Fˣ) (hv : valuation F (z : F) = 1)
    (hd : valuation F (determinant u : F) = 1) (h₂ : valuation F (2 : F) = 1) (he : Even n)
    (hr : IsRegularSemisimple (u ^ n)) : kpStarSign (scalar z * u) = kpStarSign u := by
  have h := kpStarSignScalarLaw_of_regular_pow u he hr z
  unfold KPStarSignScalarLaw at h
  rw [h, hilbertSymbol_eq_one_of_valuation_eq_one h₂ hv _, mul_one]
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_mul,
    map_pow, map_zpow₀, hd, Units.val_neg, Units.val_one, Valuation.map_neg, map_one,
    one_pow, one_zpow, one_mul]

/-- The factor on which the torsion polynomial splits has trivial star sign. -/
def KPSplitTorsionStarSign (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) : Prop :=
  Even n → n.Coprime (residueChar F) → valuation F (2 : F) = 1 →
  ∀ (g s u : GeneralLinear (r + 1) F) (x : Fˣ),
    IsTopologicalJordanDecomposition (residueChar F) g s u → s.val.charpoly.Splits →
    s.val ^ n = algebraMap F _ x → IsRegularSemisimple (g ^ n) → kpStarSign g = 1

set_option maxHeartbeats 800000 in
theorem kpSplitTorsionStarSign : KPSplitTorsionStarSign F r n := by
  intro he hp h₂ g s u x hj hsp hx hg
  obtain ⟨rfl, hc, ⟨m, hm, _, hsm⟩, hu⟩ := hj
  have hru : IsRegularSemisimple (u ^ n) := by
    rw [hc.mul_pow, show s ^ n = scalar x from Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)] at hg
    simpa only [map_inv, inv_mul_cancel_left] using isRegularSemisimple_scalar_mul hg x⁻¹
  have hlim : HasCoprimePowersTendingToOne n u := ⟨_, (residueChar_prime F).pos, hp, hu⟩
  obtain ⟨B, z, d, k, hzm, hks, hku⟩ := split_torsion_blocks hc hsp hm hsm
  let D : B.Levi F := (fun i => scalar (z i)) * d
  have hkg : k⁻¹ * (s * u) * k = B.leviEmbedding F D := by
    rw [show k⁻¹ * (s * u) * k = (k⁻¹ * s * k) * (k⁻¹ * u * k) by group, hks, hku]
    unfold D
    rw [map_mul]; rfl
  have hpow (a : GeneralLinear (r + 1) F) (j : ℕ) :
      k⁻¹ * a ^ j * k = (k⁻¹ * a * k) ^ j := by simpa using (conj_pow (a := k⁻¹) (b := a) (i := j)).symm
  have hrd := (isRegularSemisimple_conj_iff k _).mpr hru
  have hrD := (isRegularSemisimple_conj_iff k _).mpr hg
  rw [hpow, hku] at hrd
  rw [hpow, hkg] at hrD
  have hcont : Continuous fun a : GeneralLinear (r + 1) F => k⁻¹ * a * k :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hl := (hcont.tendsto 1).comp hu
  simp only [Function.comp_def, hpow, hku, mul_one, inv_mul_cancel] at hl
  obtain ⟨j, hj⟩ := (hl.eventually ((isOpen_integralGL _).mem_nhds (Subgroup.one_mem _))).exists
  have hd := kpLeviDeterminants_unit B d (pow_pos (residueChar_prime F).pos j) hj
  have hz (i) : valuation F (z i : F) = 1 := (mem_unitGroup_iff_valuation _).mp
    (mem_unitGroup_of_pow_mem hm.ne' (by rw [hzm]; exact Subgroup.one_mem _))
  have hD (i) : valuation F (determinant (D i) : F) = 1 := by
    change valuation F (determinant (scalar (z i) * d i) : F) = 1
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_mul, Units.val_pow_eq_pow_val, map_mul,
      map_pow, hz, hd, one_pow, one_mul]
  rw [← kpStarSign_eq_one_of_tendsto_coprime u h₂ he hlim hru, ← kpStarSign_conj k (s * u),
    ← kpStarSign_conj k u, hkg, hku, kpStarSign_levi_of_unit B D h₂ he hrD hD,
    kpStarSign_levi_of_unit B d h₂ he hrd hd]
  rw [← map_pow] at hrd
  exact Finset.prod_congr rfl fun i _ => sign_scalar_unit (d i) (z i) (hz i) (hd i) h₂ he
    (isRegularSemisimple_block B hrd i)

end Langlands.KazhdanPatterson

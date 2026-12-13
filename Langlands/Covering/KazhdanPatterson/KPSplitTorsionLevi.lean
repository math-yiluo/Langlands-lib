import Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport
import Langlands.Covering.KazhdanPatterson.KPHeckeRadicalSupport
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.BaseChange.LeviNormDescent
import Langlands.BaseChange.RegularLeviNormRepresentative

/-! # Integral diagonalization of a split torsion part in blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.Iwasawa _root_.Polynomial CharZeroLocalField
open TwistedVanDijk (leviEmbedding_mem_integralGL_iff)

variable {F : Type} [Field F] {r m : ℕ}
local notation "G" => GeneralLinear (r + 1) F

private theorem torsion_root {s : G} (h : s ^ m = 1) {a : F} (ha : a ∈ s.val.charpoly.roots) :
    a ^ m = 1 := by
  have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((mem_roots s.val.charpoly_monic.ne_zero).mp ha)
  have he := spectrum.subset_polynomial_aeval s.val (X ^ m : F[X]) ⟨a, hr, rfl⟩
  rw [map_pow, aeval_X, ← Units.val_pow_eq_pow_val, h, Units.val_one, spectrum.one_eq] at he
  simpa using he

private theorem block_charpoly (B : BlockShape (r + 1)) (z : Fin B.length → Fˣ) :
    (B.blockScalar F z).val.charpoly = ∏ i, (X - C (z i : F)) ^ B.size i := by
  change (B.leviEmbedding F (B.blockScalarLevi F z)).val.charpoly = _
  rw [charpoly_leviEmbedding]
  apply Finset.prod_congr rfl
  intro i _
  change (Matrix.diagonal (fun _ : Fin (B.size i) => (z i : F))).charpoly = _
  rw [Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem exists_distinct_scalars (s : G) (hs : s.val.charpoly.Splits)
    (hm : 0 < m) (h : s ^ m = 1) :
    ∃ (B : BlockShape (r + 1)) (z : Fin B.length → Fˣ), Function.Injective z ∧
      (∀ i, z i ^ m = 1) ∧ s.val.charpoly = (B.blockScalar F z).val.charpoly := by
  classical
  let R := s.val.charpoly.roots
  let D := R.toFinset
  let e := (Fintype.equivFin D).symm
  let a (i : Fin (Fintype.card D)) := (e i).val
  have ha (i) : a i ∈ R := Multiset.mem_toFinset.mp (e i).property
  have hp (i) : a i ^ m = 1 := torsion_root h (ha i)
  let z (i) := Units.mk0 (a i) (show a i ≠ 0 from fun h0 => by
    have H := hp i
    rw [h0, zero_pow hm.ne'] at H
    exact zero_ne_one H)
  have hsum : ∑ i, R.count (a i) = r + 1 := by
    refine (Equiv.sum_comp e (fun x : D => R.count x.val)).trans ?_
    rw [Finset.sum_coe_sort D (fun x => R.count x), show D = R.toFinset from rfl, 
      Multiset.toFinset_sum_count_eq]
    exact hs.natDegree_eq_card_roots.symm.trans (by simp)
  let B : BlockShape (r + 1) := ⟨_, fun i => R.count (a i),
    fun i => Multiset.count_pos.mpr (ha i), hsum⟩
  refine ⟨B, z, fun i j hij => e.injective (Subtype.ext (congrArg Units.val hij)),
    fun i => Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hp i), ?_⟩
  rw [block_charpoly, hs.eq_prod_roots_of_monic s.val.charpoly_monic, Finset.prod_multiset_map_count]
  change (∏ x ∈ D, (X - C x) ^ R.count x) = ∏ i, (X - C (a i)) ^ R.count (a i)
  exact (Finset.prod_coe_sort D (fun x => (X - C x) ^ R.count x)).symm.trans
    (Equiv.prod_comp e (fun x : D => (X - C x.val) ^ R.count x.val)).symm

private theorem mem_levi_of_distinct (B : BlockShape (r + 1)) (z : Fin B.length → Fˣ)
    (hz : Function.Injective z) (u : G) (hu : Commute (B.blockScalar F z) u) :
    u ∈ B.leviSubgroup F := by
  apply (mem_leviSubgroup_iff_offBlock_eq_zero B u).mpr
  intro i j a b hij
  have he := congrArg (fun x : G => x (B.index i a) (B.index j b)) hu.eq
  rw [B.blockScalar_mul_apply, B.mul_blockScalar_apply, mul_comm _ (z j : F)] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h => hij (hz (Units.ext h)))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A split integral prime-to-residue-characteristic torsion matrix is conjugate by an
integral element to a block scalar, with any commuting matrix in the same Levi. -/
def KPSplitTorsionLevi (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) : Prop :=
  ∀ (s u : GeneralLinear (r + 1) F), s ∈ TwistedVanDijk.integralGL F (r + 1) → Commute s u →
    s.val.charpoly.Splits → ∀ m : ℕ, 0 < m → (residueChar F).Coprime m → s ^ m = 1 →
    ∃ (B : BlockShape (r + 1)) (z : Fin B.length → Fˣ) (d : B.Levi F) (k : GeneralLinear (r + 1) F),
      k ∈ TwistedVanDijk.integralGL F (r + 1) ∧ (∀ i, scalar (z i) ∈ TwistedVanDijk.integralGL F (B.size i)) ∧
      k⁻¹ * s * k = B.blockScalar F z ∧ k⁻¹ * u * k = B.leviEmbedding F d

set_option maxHeartbeats 800000 in
theorem kpSplitTorsionLevi : KPSplitTorsionLevi F r := by
  intro s u hs hsu hsplit m hm hpm hsm
  obtain ⟨B, z, hz, hzm, hchar⟩ := exists_distinct_scalars s hsplit hm hsm
  let t := B.blockScalar F z
  have ht : t ^ m = 1 := by
    rw [show t = B.blockScalar F z from rfl, ← map_pow, show z ^ m = 1 from funext hzm, map_one]
  have hzK (i : Fin B.length) : scalar (z i) ∈ TwistedVanDijk.integralGL F (B.size i) := by
    rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
    intro _
    exact mem_unitGroup_of_pow_mem hm.ne' (by rw [hzm]; exact Subgroup.one_mem _)
  have htK : t ∈ TwistedVanDijk.integralGL F (r + 1) :=
    (leviEmbedding_mem_integralGL_iff B (B.blockScalarLevi F z)).mpr hzK
  have hmF : (m : F) ≠ 0 := by
    have hv := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hpm)
    intro he
    rw [he, map_zero] at hv
    exact zero_ne_one hv
  have hsq := (separable_X_pow_sub_C (1 : F) hmF one_ne_zero).squarefree
  have hann (a : G) (ha : a ^ m = 1) : aeval a.val (X ^ m - C (1 : F)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← Units.val_pow_eq_pow_val, ha,
      Units.val_one, sub_self]
  obtain ⟨x, hx⟩ := matrixConj_of_squarefree_annihilator_of_charpoly_eq s.val t.val
    hsq (hann s hsm) (hann t ht) hchar
  have hx' : (x⁻¹)⁻¹ * s * x⁻¹ = t := by rw [inv_inv]; exact Units.ext hx
  have hJ : IsTopologicalJordanDecomposition (residueChar F) s s 1 := by
    refine ⟨(mul_one _).symm, Commute.one_right _, ⟨m, hm, hpm, hsm⟩, ?_⟩
    simp only [one_pow]; exact tendsto_const_nhds
  obtain ⟨c, hc, -, k, hk, hck⟩ :=
    (kpIntegralJordanSupport s s 1 x⁻¹ hs hJ).mp (hx' ▸ htK)
  have hks : k⁻¹ * s * k = t := by
    rw [hck, mul_inv_rev, mul_assoc k⁻¹ c⁻¹, hc.inv_left.eq, ← mul_assoc k⁻¹ s, mul_assoc (k⁻¹ * s), inv_mul_cancel_left] at hx'
    exact hx'
  have hc' : Commute t (k⁻¹ * u * k) := by
    rw [← hks]
    simpa only [MulAut.conj_apply, inv_inv] using hsu.map (MulAut.conj k⁻¹)
  obtain ⟨d, hd⟩ := mem_levi_of_distinct B z hz _ hc'
  exact ⟨B, z, d, k, hk, hzK, hks, hd.symm⟩

end Langlands.KazhdanPatterson

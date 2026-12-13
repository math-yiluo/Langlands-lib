import Langlands.Covering.KazhdanPatterson.KPFiniteTraceDetection
import Langlands.Topology.LocallyProfiniteProof

/-! # Finite quotients from a compact order kernel and central periods -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Multiplicative

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- An integral grading with compact kernel, open center and a central element
of strictly positive degree. -/
structure CentralPeriodData (E : Type) [Group E] [TopologicalSpace E] where
  degree : E →* Multiplicative ℤ
  locallyConstant : IsLocallyConstant degree
  compact : IsCompact (degree.ker : Set E)
  centerOpen : IsOpen (Subgroup.center E : Set E)
  period : Subgroup.center E
  step : ℕ
  positive : 0 < step
  degree_period : (degree period.val).toAdd = step

namespace CentralPeriodData

variable (P : CentralPeriodData E)

theorem finiteIndex_of_period (L : Subgroup E) [L.Normal] (ho : IsOpen (L : Set E))
    (t : E) (ht : t ∈ L) (m : ℕ) (hm : 0 < m) (he : (P.degree t).toAdd = m) :
    L.FiniteIndex := by
  let d := P.degree
  let : NeZero m := ⟨hm.ne'⟩
  let φ := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp d
  have hsup : (d.ker ⊔ L).FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := φ.ker)
    intro x hx
    have hxzero : ((d x).toAdd : ZMod m) = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxzero
    have hy : x * t ^ (-k) ∈ d.ker := by
      apply MonoidHom.mem_ker.mpr
      apply toAdd.injective
      change (d (x * t ^ (-k))).toAdd = 0
      change (d t).toAdd = m at he
      rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hk, he, zsmul_eq_mul]
      change (m : ℤ) * k + (-k) * m = 0
      ring
    have h := Subgroup.mul_mem_sup hy (L.zpow_mem ht k)
    rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h
  let : CompactSpace d.ker := isCompact_iff_compactSpace.mp P.compact
  have : Finite (d.ker ⧸ L.subgroupOf d.ker) :=
    Subgroup.quotient_finite_of_isOpen _ (Subgroup.subgroupOf_isOpen _ _ ho)
  have hrel : (L.subgroupOf d.ker).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  constructor
  rw [← Subgroup.relIndex_mul_index (show L ≤ d.ker ⊔ L from le_sup_right), Subgroup.relIndex_sup_right]
  exact mul_ne_zero hrel.index_ne_zero hsup.index_ne_zero

variable [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]

include P in
theorem exists_separating_quotient (f : SchwartzBruhat E) (z : E) :
    ∃ L : Subgroup E, L.Normal ∧ L.FiniteIndex ∧ IsOpen (L : Set E) ∧
      ∀ x, f x ≠ 0 → z⁻¹ * x ∈ L → f x = f z := by
  classical
  let d := P.degree
  let C := Function.support f
  have hC : IsCompact C := Hecke.TestFunction.isCompact_support f
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let a (x : C) := (d (z⁻¹ * x.val)).toAdd.natAbs
  have ha : IsLocallyConstant a :=
    (P.locallyConstant.comp_continuous (continuous_const.mul continuous_subtype_val)).comp
      (fun u => u.toAdd.natAbs)
  obtain ⟨b, hb⟩ := ha.range_finite.bddAbove
  let p := P.period.val ^ (b + 1)
  let m := (b + 1) * P.step
  have hm : b < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self b)
    (Nat.le_mul_of_pos_right _ P.positive)
  have hp : (d p).toAdd = (m : ℤ) := by
    dsimp [d, p, m]
    rw [map_pow, toAdd_pow, P.degree_period, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  let U := {x : E | f (z * x) = f z} ∩ (d.ker : Set E) ∩ (Subgroup.center E : Set E)
  have ho : IsOpen U := (((f.locallyConstant.comp_continuous
    (continuous_const.mul continuous_id)).isOpen_fiber (f z)).inter
      (P.locallyConstant.isOpen_fiber 1)).inter P.centerOpen
  obtain ⟨K, _, hK⟩ := (Topology.LocallyProfiniteProof.vanDantzig E).mp
    Topology.isLocallyProfinite_of_mathlib |>.2 U
      (ho.mem_nhds ⟨⟨by simp, d.ker.one_mem⟩, (Subgroup.center E).one_mem⟩)
  let L := K.toSubgroup ⊔ Subgroup.zpowers p
  have hc : Subgroup.zpowers p ≤ Subgroup.center E :=
    Subgroup.zpowers_le.mpr ((Subgroup.center E).pow_mem P.period.property _)
  let : (Subgroup.zpowers p).Normal := Subgroup.normal_of_le_center hc
  let : L.Normal := Subgroup.normal_of_le_center (sup_le (fun _ hx => (hK hx).2) hc)
  have hL : IsOpen (L : Set E) := Subgroup.isOpen_mono le_sup_left K.isOpen
  refine ⟨L, inferInstance, P.finiteIndex_of_period L hL p
    ((le_sup_right : Subgroup.zpowers p ≤ L) (Subgroup.mem_zpowers p)) m (by omega) hp, hL, ?_⟩
  intro x hx hxL
  obtain ⟨y, hy, w, hw, he⟩ := Subgroup.mem_sup_of_normal_right.mp hxL
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have hy' : d y = 1 := (hK hy).1.2
  have hdeg : (d (z⁻¹ * x)).toAdd = k * m := by
    rw [← he, map_mul, hy', one_mul, map_zpow, toAdd_zpow, hp, zsmul_eq_mul, Int.cast_id]
  have hlt : (d (z⁻¹ * x)).toAdd.natAbs < m := lt_of_le_of_lt (hb ⟨⟨x, hx⟩, rfl⟩) hm
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (show (m : ℤ) ∣ (d (z⁻¹ * x)).toAdd from ⟨k, hdeg.trans (mul_comm ..)⟩) (by simpa using hlt)
  have hk : k = 0 := (mul_eq_zero.mp (hdeg.symm.trans hzero)).resolve_right (by omega)
  rw [hk, zpow_zero, mul_one] at he
  have hfy : f (z * y) = f z := (hK hy).1.1
  rwa [he, mul_inv_cancel_left] at hfy

end CentralPeriodData

/-- The central values are determined by tempered traces for a compact central
quotient with a grading as above. -/
theorem KPTemperedTraceVanishing.eq_zero_of_centralPeriod
    [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    [MeasurableSpace E] [BorelSpace E] [CompactSpace (E ⧸ Subgroup.center E)]
    (P : CentralPeriodData E) (μ : Measure E) [μ.IsHaarMeasure] (f : SchwartzBruhat E)
    (ht : KPTemperedTraceVanishing μ f) (z : E) (hz : z ∈ Subgroup.center E) : f z = 0 := by
  obtain ⟨L, hN, hI, ho, hs⟩ := P.exists_separating_quotient f z
  let : DiscreteTopology (E ⧸ L) := QuotientGroup.discreteTopology ho
  have hq : IsLocallyConstant (QuotientGroup.mk' L) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_quotient_mk')
  refine ht.eq_zero_of_finiteQuotient μ f (QuotientGroup.mk' L) hq
    (QuotientGroup.mk'_surjective _) z hz ?_
  intro x hx he
  exact hs x hx (QuotientGroup.eq.mp he.symm)

end Langlands.KazhdanPatterson

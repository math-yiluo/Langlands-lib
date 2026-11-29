import Langlands.Geometry.Building.TorusFiltration.ResiduePowerProof
import Langlands.Geometry.Building.TorusFiltration.ResiduePowerStatement
import Langlands.Geometry.Building.TorusFiltration.CongruenceProof
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof
import Langlands.GroupScheme.IntegralModel.CongruencePowers
import Langlands.LocalField.AlgebraicExtensionValuation
import Langlands.LocalField.ResidueNormalization

/-! # Residue-characteristic powers in the minimal congruent torus filtration

This module proves `MinimalCongruentResiduePowerStatement`: for `0 < r ≤ s` with
`s ≤ 2 r` and `s ≤ r + 1`, the `p`th power map, `p` the residue characteristic,
sends `T(K)_r` into `T(K)_s`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.LocalField

section UnitPowers

variable {L : Type*} [Field L] (ω : AddValuation L (WithTop ℝ))

private theorem addValuation_natCast_nonneg (n : ℕ) : 0 ≤ ω (n : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (le_of_eq ω.map_one.symm)) (ω.map_add _ _)

/-- The binomial expansion to second order with an integral remainder:
`(1 + y) ^ n = 1 + n y + y ^ 2 z` with `ω z ≥ 0` whenever `ω y ≥ 0`. -/
private theorem one_add_pow_eq {y : L} (hy : 0 ≤ ω y) (n : ℕ) :
    ∃ z : L, 0 ≤ ω z ∧ (1 + y) ^ n = 1 + n * y + y ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := ih
    refine ⟨n + (1 + y) * z, ?_, ?_⟩
    · have h1 : 0 ≤ ω (1 + y) :=
        le_trans (le_min (le_of_eq ω.map_one.symm) hy) (ω.map_add _ _)
      refine le_trans (le_min (addValuation_natCast_nonneg ω n) ?_) (ω.map_add _ _)
      rw [ω.map_mul]
      exact add_nonneg h1 hz
    · rw [pow_succ, h]
      push_cast
      ring

/-- If `ω p ≥ 1`, the `p`th power of a unit congruent to one to depth `r > 0`
is congruent to one to every depth `s ≤ min (2 r) (r + 1)`. -/
theorem pow_mem_addValuationUnitFiltration (p : ℕ)
    (hp : ((1 : ℝ) : WithTop ℝ) ≤ ω (p : L)) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hs₂ : s ≤ 2 * r) (hs₁ : s ≤ r + 1) {x : Lˣ}
    (hx : x ∈ addValuationUnitFiltration ω r) :
    x ^ p ∈ addValuationUnitFiltration ω s := by
  rw [mem_addValuationUnitFiltration_of_pos ω hr] at hx
  rw [mem_addValuationUnitFiltration_of_pos ω (hr.trans_le hrs)]
  have hr0 : (0 : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr r.2
  obtain ⟨z, hz, hexp⟩ := one_add_pow_eq ω (hr0.trans hx) p
  have hxp : ((x ^ p : Lˣ) : L) - 1 = p * ((x : L) - 1) + ((x : L) - 1) ^ 2 * z := by
    rw [Units.val_pow_eq_pow_val, show (x : L) = 1 + ((x : L) - 1) by ring, hexp]
    ring
  rw [hxp]
  refine le_trans (le_min ?_ ?_) (ω.map_add _ _)
  · rw [ω.map_mul]
    have hs : (s : ℝ) ≤ 1 + r := by
      have := NNReal.coe_le_coe.mpr hs₁
      push_cast at this
      linarith
    calc ((s : ℝ) : WithTop ℝ) ≤ ((1 + r : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hs
      _ = ((1 : ℝ) : WithTop ℝ) + ((r : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
      _ ≤ ω (p : L) + ω ((x : L) - 1) := add_le_add hp hx
  · rw [ω.map_mul, ω.map_pow, two_nsmul]
    have hs : (s : ℝ) ≤ r + r := by
      have := NNReal.coe_le_coe.mpr hs₂
      push_cast at this
      linarith
    calc ((s : ℝ) : WithTop ℝ) ≤ ((r + r : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hs
      _ = ((r : ℝ) : WithTop ℝ) + ((r : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
      _ ≤ ω ((x : L) - 1) + ω ((x : L) - 1) := add_le_add hx hx
      _ = ω ((x : L) - 1) + ω ((x : L) - 1) + 0 := (add_zero _).symm
      _ ≤ ω ((x : L) - 1) + ω ((x : L) - 1) + ω z := add_le_add le_rfl hz

end UnitPowers

end Langlands.LocalField

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "O" => fixedFieldIntegers F
local notation "p" => ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))

/-- Positive-depth geometric character congruences of a torus over `K` satisfy
the same power estimate. -/
theorem pow_mem_localGeometricCharacterCongruence
    (S : CommGroupScheme (Spec (CommRingCat.of K))) {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (hs₂ : s ≤ 2 * r) (hs₁ : s ≤ r + 1) {t : rationalPoints S.toGrp}
    (ht : t ∈ localGeometricCharacterCongruence F S r) :
    t ^ p ∈ localGeometricCharacterCongruence F S s := by
  rw [localGeometricCharacterCongruence, mem_extendedCharacterCongruence,
    mem_characterCongruence] at ht ⊢
  intro χ
  rw [map_pow, map_pow]
  exact Langlands.LocalField.pow_mem_addValuationUnitFiltration _ p
    (one_le_algebraicExtensionAddValuation_residueChar F) hr hrs hs₂ hs₁ (ht χ)

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
  (hT : IsTorus T.toGrp)

omit [IsAffine T.X.left] in
private theorem rationalPoints_commute (a b : rationalPoints T.toGrp) : Commute a b := by
  let : IsCommMonObj T.toGrp.X := T.comm
  exact mul_comm a b

set_option maxHeartbeats 1100000 in
/-- The power estimate on a shallow term. Elements whose `p`th power has depth `s`
form a subgroup, which contains both kinds of generators of the shallow term. -/
private theorem pow_mem_of_mem_shallow (q : Set.Iio (1 : ℝ≥0)) {s : ℝ≥0}
    (hq : 0 < (q : ℝ≥0)) (hqs : (q : ℝ≥0) ≤ s) (hs₂ : s ≤ 2 * q) (hs₁ : s ≤ q + 1)
    {g : rationalPoints T.toGrp} (hg : g ∈ minimalCongruentShallowSubgroup F T hT q) :
    g ^ p ∈ minimalCongruentPoints F T hT s := by
  let P := minimalCongruentPoints F T hT s
  let H : Subgroup (rationalPoints T.toGrp) :=
    { carrier := {x | x ^ p ∈ P}
      one_mem' := by
        change (1 : rationalPoints T.toGrp) ^ p ∈ P
        rw [one_pow]
        exact P.one_mem
      mul_mem' := by
        intro a b ha hb
        change (a * b) ^ p ∈ P
        rw [(rationalPoints_commute F T a b).mul_pow]
        exact P.mul_mem ha hb
      inv_mem' := by
        intro a ha
        change a⁻¹ ^ p ∈ P
        rw [inv_pow]
        exact P.inv_mem ha }
  have hpO : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O :=
    IntegralModel.residueChar_mem_maximalIdeal (R := O)
  suffices hle : minimalCongruentShallowSubgroup F T hT q ≤ H from hle hg
  rw [minimalCongruentShallowSubgroup, ite_eq_right hq.ne']
  refine sup_le ?_ ?_
  · intro x hx
    change x ^ p ∈ P
    rw [← (connectedNeronModel F T hT).congruenceSubgroupAt_one] at hx
    have h2 := (connectedNeronModel F T hT).pow_mem_congruenceSubgroupAt_succ 1 p hpO hx
    rw [show (1 + 1 : ℕ+) = 2 from rfl, ← minimalCongruentPoints_pnat F T hT 2] at h2
    refine minimalCongruentPoints_antitone F T hT ?_ h2
    have hq1 : (q : ℝ≥0) < 1 := q.property
    have : s < 2 := lt_of_le_of_lt hs₁ (by
      calc (q : ℝ≥0) + 1 < 1 + 1 := (add_lt_add_iff_right 1).mpr hq1
        _ = 2 := one_add_one_eq_two)
    simpa using this.le
  · refine iSup_le fun S => iSup_le fun hS => iSup_le fun f => ?_
    let : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS.isTorus
    rintro _ ⟨t, ht, rfl⟩
    change (rationalPoints.map (CommGroupScheme.groupHom f) t) ^ p ∈ P
    rw [← map_pow]
    have ht' := pow_mem_localGeometricCharacterCongruence F S hq hqs hs₂ hs₁ ht
    rw [← localTorusFiltration_eq_geometric_of_induced F S hS (hq.trans_le hqs),
      ← minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS] at ht'
    exact minimalCongruentFunctoriality F S T hS.isTorus hT f s ⟨_, ht', rfl⟩

/-- The power estimate at depth at least one, from the congruence power lemma on
the model of the fractional part of the depth. -/
private theorem pow_mem_of_one_le {r s : ℝ≥0} (hr : 1 ≤ r) (hs₁ : s ≤ r + 1)
    {g : rationalPoints T.toGrp} (hg : g ∈ minimalCongruentPoints F T hT r) :
    g ^ p ∈ minimalCongruentPoints F T hT s := by
  have hpO : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O :=
    IntegralModel.residueChar_mem_maximalIdeal (R := O)
  obtain ⟨q, n, hqn⟩ := exists_depthParts r
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have hq1 : (q : ℝ≥0) < 1 := q.property
      rw [Nat.cast_zero, add_zero] at hqn
      exact absurd (hqn ▸ hq1) (not_lt.mpr hr)
    · exact h0
  let k : ℕ+ := ⟨n, hn⟩
  let M := minimalCongruentModel F T hT q
  have hM : M.val.integralPoints = minimalCongruentShallowSubgroup F T hT q :=
    M.property.2.2.trans (minimalCongruentPoints_of_lt_one F T hT q)
  have h1 := minimalCongruentPoints_add_pnat F T hT q k M.val M.property.1 hM
  have h2 := minimalCongruentPoints_add_pnat F T hT q (k + 1) M.val M.property.1 hM
  have hg' : g ∈ M.val.congruenceSubgroupAt k := by
    rw [← h1]
    convert hg using 2
    exact hqn
  have hgp := M.val.pow_mem_congruenceSubgroupAt_succ k p hpO hg'
  rw [← h2] at hgp
  refine minimalCongruentPoints_antitone F T hT ?_ hgp
  have hk : (((k + 1 : ℕ+) : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 := by
    rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hk, ← add_assoc, hqn]
  exact hs₁

/-- For `0 < r ≤ s ≤ min (2 r) (r + 1)`, the `p`th power, `p` the residue
characteristic, sends `T(K)_r` into `T(K)_s`. -/
theorem minimalCongruentResiduePower_byDepth : MinimalCongruentResiduePowerStatement.{u} := by
  intro F _ _ _ _ T _ hT r s hr hrs hs₂ hs₁ g hg
  rcases lt_or_ge r 1 with hr1 | hr1
  · let q : Set.Iio (1 : ℝ≥0) := ⟨r, hr1⟩
    change g ∈ minimalCongruentPoints F T hT (q : ℝ≥0) at hg
    rw [minimalCongruentPoints_of_lt_one] at hg
    exact pow_mem_of_mem_shallow F T hT q hr hrs hs₂ hs₁ hg
  · exact pow_mem_of_one_le F T hT hr1 hs₁ hg

end Langlands.Geometry.Building

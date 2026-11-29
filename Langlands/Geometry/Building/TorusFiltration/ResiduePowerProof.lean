import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof
import Langlands.Geometry.Building.TorusFiltration.ResiduePowerStatement
import Langlands.Geometry.Building.TorusFiltration.CongruenceProof
import Langlands.Geometry.Building.TorusFiltration.FunctorialityProof
import Langlands.Geometry.Building.TorusFiltration.InducedStandardShift
import Langlands.Geometry.Building.TorusFiltration.ZeroPlusRadicalComparison
import Langlands.GroupScheme.IntegralModel.CongruencePowers
import Langlands.LocalField.AlgebraicExtensionValuation
import Langlands.LocalField.ResidueNormalization

/-! # Residue-characteristic powers in the minimal congruent torus filtration: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

section Units

variable {L : Type*} [Field L] (ω : AddValuation L (WithTop ℝ))

private theorem natCast_nonneg (n : ℕ) : 0 ≤ ω (n : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by rw [ω.map_one])) (ω.map_add _ _)

/-- For integral `y`, `(1 + y) ^ n = 1 + n y + y ^ 2 z` with `z` integral. -/
private theorem exists_one_add_pow {y : L} (hy : 0 ≤ ω y) (n : ℕ) :
    ∃ z : L, 0 ≤ ω z ∧ (1 + y) ^ n = 1 + n * y + y ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := ih
    refine ⟨n + (1 + y) * z, ?_, ?_⟩
    · have h1 : 0 ≤ ω (1 + y) := le_trans (le_min (by rw [ω.map_one]) hy) (ω.map_add _ _)
      refine le_trans (le_min (natCast_nonneg ω n) ?_) (ω.map_add _ _)
      rw [ω.map_mul]
      exact add_nonneg h1 hz
    · rw [pow_succ, h]
      push_cast
      ring

/-- If `v(p) ≥ 1`, the `p`th power maps the unit congruence subgroup of depth `r`
into that of depth `s` whenever `s ≤ 2 r` and `s ≤ r + 1`. -/
theorem pow_mem_addValuationUnitFiltration (p : ℕ) (hp : (1 : WithTop ℝ) ≤ ω (p : L))
    {r s : ℝ≥0} (hs₂ : s ≤ 2 * r) (hs₁ : s ≤ r + 1) {x : Lˣ}
    (hx : x ∈ addValuationUnitFiltration ω r) : x ^ p ∈ addValuationUnitFiltration ω s := by
  obtain ⟨hx0, hx1⟩ := hx
  have hr0 : (0 : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ) := by exact_mod_cast r.coe_nonneg
  obtain ⟨z, hz, hpow⟩ := exists_one_add_pow ω (le_trans hr0 hx1) p
  refine ⟨?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, ω.map_pow, hx0, smul_zero]
  · have hxy : ((x ^ p : Lˣ) : L) - 1 =
        (p : L) * ((x : L) - 1) + ((x : L) - 1) * ((x : L) - 1) * z := by
      rw [Units.val_pow_eq_pow_val, show (x : L) ^ p = (1 + ((x : L) - 1)) ^ p by ring, hpow]
      ring
    have hsr : (s : ℝ) ≤ 1 + r := by
      have h := NNReal.coe_le_coe.mpr hs₁
      push_cast at h
      linarith
    have hsr2 : (s : ℝ) ≤ r + r := by
      have h := NNReal.coe_le_coe.mpr hs₂
      push_cast at h
      linarith
    rw [hxy]
    refine le_trans (le_min ?_ ?_) (ω.map_add _ _)
    · rw [ω.map_mul]
      calc ((s : ℝ) : WithTop ℝ) ≤ ((1 + (r : ℝ) : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hsr
        _ = 1 + ((r : ℝ) : WithTop ℝ) := by rw [WithTop.coe_add, WithTop.coe_one]
        _ ≤ ω (p : L) + ω ((x : L) - 1) := add_le_add hp hx1
    · rw [ω.map_mul, ω.map_mul]
      calc ((s : ℝ) : WithTop ℝ) ≤ (((r : ℝ) + r : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hsr2
        _ = ((r : ℝ) : WithTop ℝ) + ((r : ℝ) : WithTop ℝ) + 0 := by
          rw [WithTop.coe_add, add_zero]
        _ ≤ ω ((x : L) - 1) + ω ((x : L) - 1) + ω z := add_le_add (add_le_add hx1 hx1) hz

end Units

/-- The same power estimate for the congruence subgroups tested on all characters
after a scalar extension. -/
theorem pow_mem_extendedCharacterCongruence {k L : Type u} [Field k] [Field L] [Algebra k L]
    (ω : AddValuation L (WithTop ℝ)) (G : GroupScheme (Spec (CommRingCat.of k)))
    (p : ℕ) (hp : (1 : WithTop ℝ) ≤ ω (p : L)) {r s : ℝ≥0} (hs₂ : s ≤ 2 * r)
    (hs₁ : s ≤ r + 1) {g : rationalPoints G} (hg : g ∈ extendedCharacterCongruence k L ω G r) :
    g ^ p ∈ extendedCharacterCongruence k L ω G s := by
  rw [mem_extendedCharacterCongruence, mem_characterCongruence] at hg
  rw [mem_extendedCharacterCongruence, map_pow, mem_characterCongruence]
  intro χ
  rw [map_pow]
  exact pow_mem_addValuationUnitFiltration ω p hp hs₂ hs₁ (hg χ)

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

/-- The residue characteristic of the maximal unramified extension has normalized
valuation at least one in the separable closure; the valuation is infinite when `F`
has positive characteristic. -/
theorem one_le_algebraicExtensionAddValuation_residueChar :
    (1 : WithTop ℝ) ≤ algebraicExtensionAddValuation F Ω
      ((ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F)) : ℕ) : Ω) := by
  set p := ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))
  have hO : (p : fixedFieldIntegers F) ∈ IsLocalRing.maximalIdeal (fixedFieldIntegers F) :=
    IntegralModel.residueChar_mem_maximalIdeal
  have hF : (p : FML.ringOfIntegers F) ∈ IsLocalRing.maximalIdeal (FML.ringOfIntegers F) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu' := hu.map (integerToFixedField F)
    rw [map_natCast] at hu'
    exact (IsLocalRing.mem_maximalIdeal _).mp hO hu'
  have hord := (FML.mem_maximalIdeal_iff_ord_pos F _).mp hF
  have hcoe : ((p : FML.ringOfIntegers F) : F) = (p : F) := by push_cast; rfl
  rw [hcoe] at hord
  rw [show (p : Ω) = algebraMap F Ω (p : F) from (map_natCast _ p).symm]
  cases h : FML.ord F (p : F) with
  | top =>
    rw [(FML.ord_eq_top_iff F).mp h, map_zero, AddValuation.map_zero]
    exact le_top
  | coe n =>
    rw [algebraicExtensionAddValuation_base_of_ord_eq F Ω h]
    rw [h] at hord
    have hn : (1 : ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast hord
      exact_mod_cast this
    rw [← WithTop.coe_one]
    exact WithTop.coe_le_coe.mpr hn

end Local

set_option maxHeartbeats 1600000 in
/-- The `p`th power, for the residue characteristic `p`, carries depth `r` into
depth `s` of the minimal congruent filtration when `0 < r ≤ s ≤ min (2 r) (r + 1)`. -/
theorem minimalCongruentResiduePower : MinimalCongruentResiduePowerStatement.{u} := by
  intro F _ _ _ _ T _ hT r s hr hrs hs₂ hs₁ g hg
  set p := ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F)) with hpdef
  have hpO : (p : fixedFieldIntegers F) ∈ IsLocalRing.maximalIdeal (fixedFieldIntegers F) :=
    IntegralModel.residueChar_mem_maximalIdeal
  by_cases h₁ : 1 ≤ r
  · -- Depth at least one: a congruence level of one smooth model.
    obtain ⟨q, n, hqn⟩ := exists_depthParts r
    have hn : 0 < n := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      rw [Nat.cast_zero, add_zero] at hqn
      exact (not_lt.mpr h₁) (hqn ▸ Set.mem_Iio.mp q.property)
    let n' : ℕ+ := ⟨n, hn⟩
    let M := minimalCongruentModel F T hT q
    have hM : M.val.integralPoints = minimalCongruentShallowSubgroup F T hT q :=
      M.property.2.2.trans (minimalCongruentPoints_of_lt_one F T hT q)
    have hlevel := minimalCongruentPoints_add_pnat F T hT q n' M.val M.property.1 hM
    have hnext := minimalCongruentPoints_add_pnat F T hT q (n' + 1) M.val M.property.1 hM
    have hg' : g ∈ M.val.congruenceSubgroupAt n' := by
      rw [← hlevel]
      rw [← hqn] at hg
      exact hg
    have hpow := M.val.pow_mem_congruenceSubgroupAt_succ n' p hpO hg'
    rw [← hnext] at hpow
    have hdepth : (q : ℝ≥0) + (((n' + 1 : ℕ+) : ℕ) : ℝ≥0) = r + 1 := by
      rw [← hqn, PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one, add_assoc]
      rfl
    rw [hdepth] at hpow
    exact minimalCongruentPoints_antitone F T hT hs₁ hpow
  · -- Depth below one: check the generators of the shallow subgroup.
    have hr₁ : r < 1 := lt_of_not_ge h₁
    let q : Set.Iio (1 : ℝ≥0) := ⟨r, hr₁⟩
    have hs0 : 0 < s := lt_of_lt_of_le hr hrs
    have hs2 : s ≤ ((((1 : ℕ+) + 1 : ℕ+) : ℕ) : ℝ≥0) := by
      have : (((((1 : ℕ+) + 1 : ℕ+) : ℕ) : ℝ≥0)) = 1 + 1 := by
        rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
      rw [this]
      exact hs₁.trans (add_le_add hr₁.le le_rfl)
    let : IsCommMonObj T.toGrp.X := T.comm
    let H : Subgroup (rationalPoints T.toGrp) :=
      { carrier := {x | x ^ p ∈ minimalCongruentPoints F T hT s}
        one_mem' := by
          simp only [Set.mem_ofPred_eq, one_pow]
          exact Subgroup.one_mem _
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [(show Commute a b from mul_comm a b).mul_pow]
          exact Subgroup.mul_mem _ ha hb
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [inv_pow]
          exact Subgroup.inv_mem _ ha }
    have hgen : minimalCongruentShallowSubgroup F T hT q ≤ H := by
      rw [minimalCongruentShallowSubgroup, ite_eq_right (show (q : ℝ≥0) ≠ 0 from hr.ne')]
      refine sup_le ?_ ?_
      · -- The first congruence subgroup of the connected Néron model.
        intro x hx
        have hx' : x ∈ (connectedNeronModel F T hT).congruenceSubgroupAt 1 := by
          rw [IntegralModel.congruenceSubgroupAt_one]
          exact hx
        have hpow := (connectedNeronModel F T hT).pow_mem_congruenceSubgroupAt_succ 1 p hpO hx'
        rw [← minimalCongruentPoints_pnat F T hT (1 + 1)] at hpow
        exact minimalCongruentPoints_antitone F T hT hs2 hpow
      · -- The images of the standard subgroups of induced tori.
        refine iSup_le fun S => iSup_le fun hS => iSup_le fun f => ?_
        rintro _ ⟨t, ht, rfl⟩
        change (rationalPoints.map (CommGroupScheme.groupHom f) t) ^ p ∈
          minimalCongruentPoints F T hT s
        rw [← map_pow]
        let : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS.isTorus
        have ht' : t ^ p ∈ localGeometricCharacterCongruence F S s :=
          pow_mem_extendedCharacterCongruence _ _ p
            (one_le_algebraicExtensionAddValuation_residueChar F) hs₂ hs₁ ht
        rw [← localTorusFiltration_eq_geometric_of_induced F S hS hs0,
          ← minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS s] at ht'
        exact minimalCongruentFunctoriality F S T hS.isTorus hT f s ⟨t ^ p, ht', rfl⟩
    have hg' : g ∈ minimalCongruentShallowSubgroup F T hT q := by
      rw [← minimalCongruentPoints_of_lt_one]
      exact hg
    exact hgen hg'

end Langlands.Geometry.Building

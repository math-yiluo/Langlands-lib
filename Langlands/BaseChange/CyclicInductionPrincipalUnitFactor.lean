import Langlands.AllField.LocalField.SmoothCharacterNormProof
import Langlands.BaseChange.CyclicInductionLieParahoricShift
import Langlands.BaseChange.FundamentalLemmaTwistedMatching
import Langlands.BaseChange.PadicSubfieldNormalization
import Langlands.LocalField.SuppliedPadicExtension

/-! # A noncentral factor after translating a principal unit -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko CyclicInductionLieParahoricShift IntermediateField IsLocalRing Unramified
  ValuativeRel
open scoped IntermediateField

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]

local notation "L" => F.Carrier
local notation "A" => K.Carrier
local notation "S" => K.canonicalTopologicalData.toLocalFieldData

omit [IsScalarTower (Padic p) L A] in
private theorem normalizedAbs_lt_one_iff (z : A) :
    (S).normalizedAbs z < 1 ↔ valuation A z < 1 := by
  have h := (S).normalizedAbs_lt_zpow_iff z 0
  rw [zpow_zero, WithZero.exp_zero] at h
  rw [h]
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt A
  change e (valuation A z) < 1 ↔ _
  rw [← map_one e, e.strictMono.lt_iff_lt]

/-- The principal congruence condition is preserved and reflected by a
finite extension of \(p\)-adic fields. -/
theorem padicAlgebraMap_valuation_lt_one_iff (z : L) :
    valuation A (algebraMap L A z) < 1 ↔ valuation L z < 1 := by
  let : ValuativeExtension L A :=
    LocalField.valuativeExtension_of_continuous (continuous_padicField_algebraMap F K)
  rw [← (valuation L).vlt_one_iff, ← (valuation A).vlt_one_iff, ← map_one (algebraMap L A),
    ValuativeExtension.vlt_iff_vlt]

/-- Membership in the radical of the integral closure is equivalent to
strict valuation less than one for its image in the upper field. -/
theorem subfieldMaximalIdeal_iff_valuation_lt_one [FiniteDimensional L A]
    (z : subfieldIntegers L A) :
    z ∈ subfieldMaximalIdeal L A ↔ valuation A (z : A) < 1 := by
  let : IsDiscreteValuationRing (subfieldIntegers L A) := subfieldIntegers_isDiscreteValuationRing L A
  let e := padicSubfieldIntegerEquiv F K
  rw [subfieldMaximalIdeal_eq, mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hz
    have h : ¬ IsUnit (e z) := fun hu => hz (by simpa only [e.symm_apply_apply] using hu.map e.symm)
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp h
  · intro hz hu
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hz) (hu.map e)

/-- For a principal unit outside the base field, a principal scalar translate
has a nonzero shifted part with the same simple field. In every factorization
of the shifted part as a scale times a principal unit, the scale is noncentral. -/
def CyclicInductionPrincipalUnitFactorStatement : Prop :=
  have := ‹IsScalarTower (Padic p) F.Carrier K.Carrier›;
  ∀ (z : Aˣ), (z : A) ∉ Set.range (algebraMap L A) → valuation A ((z : A) - 1) < 1 →
    ∃ (η : Lˣ) (x : Aˣ), valuation L ((η : L) - 1) < 1 ∧ valuation A ((x : A)) < 1 ∧
      (z : A) = algebraMap L A (η : L) * (1 + (x : A)) ∧ L⟮(x : A)⟯ = L⟮(z : A)⟯ ∧
      ∀ δ y : Aˣ, x = δ * y → valuation A ((y : A) - 1) < 1 →
        (δ : A) ∉ Set.range (algebraMap L A)

set_option maxHeartbeats 1200000 in
theorem cyclicInductionPrincipalUnitFactor : CyclicInductionPrincipalUnitFactorStatement.{u,v} F K := by
  intro z hz hprincipal
  let ι := algebraMap L A
  have hι : Continuous ι := continuous_padicField_algebraMap F K
  let O := F.canonicalTopologicalData.Integers
  let f (a : L) := (S).normalizedAbs ((z : A) - ι a)
  have hsub : Continuous (fun a : L => (z : A) - ι a) := by
    let : TopologicalSpace A := K.canonicalTopologicalData.topology
    let : IsModuleTopology (Padic p) A := K.canonicalTopologicalData.moduleTopology
    let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing (Padic p) A
    exact continuous_const.sub hι
  have hf : Continuous f := (S).continuous_normalizedAbs.comp hsub
  obtain ⟨a, ha, hmin⟩ := F.canonicalTopologicalData.toLocalFieldData.isCompact_integers.exists_isMinOn
    (show (O : Set L).Nonempty from ⟨1, O.one_mem⟩) hf.continuousOn
  have hz1 : (S).normalizedAbs ((z : A) - 1) < 1 := (normalizedAbs_lt_one_iff K _).mpr hprincipal
  have hza : (S).normalizedAbs ((z : A) - ι a) < 1 := by
    apply lt_of_le_of_lt (hmin (O.one_mem : (1 : L) ∈ O))
    simpa only [f, map_one] using hz1
  have haK : (S).normalizedAbs (ι a - 1) < 1 := by
    have hh := (S).normalizedAbs_add_le_max ((z : A) - 1) (-((z : A) - ι a))
    rw [show (z : A) - 1 + -((z : A) - ι a) = ι a - 1 by ring, (S).normalizedAbs_neg] at hh
    exact hh.trans_lt (max_lt hz1 hza)
  have haL : valuation L (a - 1) < 1 := by
    apply (padicAlgebraMap_valuation_lt_one_iff F K _).mp
    rw [map_sub, map_one]
    exact (normalizedAbs_lt_one_iff K _).mp haK
  have ha0 : a ≠ 0 := ne_zero_of_val_sub_one_lt_one haL
  let η := Units.mk0 a ha0
  let b := (z : A) - ι a
  have hb : b ≠ 0 := fun h => hz ⟨a, (sub_eq_zero.mp h).symm⟩
  have hιa0 : ι a ≠ 0 := (map_ne_zero ι).mpr ha0
  let x := Units.mk0 (b * ι a⁻¹) (mul_ne_zero hb ((map_ne_zero ι).mpr (inv_ne_zero ha0)))
  have hηK : (S).normalizedAbs (ι a) = 1 :=
    ((S).normalizedAbs_eq_one_iff_valuation_eq_one _).mpr
      (val_eq_one_of_val_sub_one_lt_one ((normalizedAbs_lt_one_iff K _).mp haK))
  have hbase : ι a * (x : A) = b := by
    change ι a * (b * ι a⁻¹) = b
    rw [map_inv₀, mul_left_comm, mul_inv_cancel₀ hιa0, mul_one]
  have hxabs : (S).normalizedAbs (x : A) = f a := by
    change (S).normalizedAbs (x : A) = (S).normalizedAbs b
    rw [← hbase, (S).normalizedAbs_mul, hηK, one_mul]
  refine ⟨η, x, haL, (normalizedAbs_lt_one_iff K _).mp (hxabs.trans_lt hza), ?_, ?_, ?_⟩
  · change (z : A) = ι a * (1 + (x : A))
    rw [mul_add, mul_one, hbase]
    dsimp only [b]
    ring
  · change L⟮b * ι a⁻¹⟯ = L⟮(z : A)⟯
    rw [IntermediateField.adjoin_simple_mul_algebraMap _ _ (inv_ne_zero ha0)]
    change L⟮(z : A) - ι a⟯ = _
    rw [sub_eq_add_neg, ← map_neg]
    exact IntermediateField.adjoin_simple_add_algebraMap (z : A) (-a)
  · intro δ y hxy hy ⟨c, hc⟩
    let a' := a + a * c
    have hyabs : (S).normalizedAbs ((y : A) - 1) < 1 := (normalizedAbs_lt_one_iff K _).mpr hy
    have hynorm : (S).normalizedAbs (y : A) = 1 :=
      ((S).normalizedAbs_eq_one_iff_valuation_eq_one _).mpr (val_eq_one_of_val_sub_one_lt_one hy)
    have hxy' : (x : A) = (δ : A) * (y : A) := congrArg Units.val hxy
    have hnew : (z : A) - ι a' = (ι a * (δ : A)) * ((y : A) - 1) := by
      have h := hbase
      rw [hxy'] at h
      change ι a * ((δ : A) * (y : A)) = (z : A) - ι a at h
      dsimp only [a']
      rw [map_add, map_mul, hc, ← sub_sub, ← h]
      ring
    have hold : f a = (S).normalizedAbs (ι a * (δ : A)) := by
      change (S).normalizedAbs b = _
      rw [← hbase, hxy', ← mul_assoc, (S).normalizedAbs_mul, hynorm, mul_one]
    have hpos : 0 < (S).normalizedAbs (ι a * (δ : A)) :=
      lt_of_le_of_ne ((S).normalizedAbs_nonneg _) (Ne.symm (fun h =>
        (mul_ne_zero hιa0 δ.ne_zero) (((S).normalizedAbs_eq_zero_iff _).mp h)))
    have himprove : f a' < f a := by
      change (S).normalizedAbs ((z : A) - ι a') < f a
      rw [hnew, (S).normalizedAbs_mul, hold]
      exact mul_lt_of_lt_one_right hpos hyabs
    have hnew' : (S).normalizedAbs (ι a') ≤ 1 := by
      have h := (S).normalizedAbs_add_le_max (z : A) (-((z : A) - ι a'))
      rw [show (z : A) + -((z : A) - ι a') = ι a' by ring, (S).normalizedAbs_neg] at h
      have hzunit : (S).normalizedAbs (z : A) = 1 :=
        ((S).normalizedAbs_eq_one_iff_valuation_eq_one _).mpr (val_eq_one_of_val_sub_one_lt_one hprincipal)
      rw [hzunit] at h
      exact h.trans (max_le le_rfl (himprove.trans hza).le)
    have ha' : a' ∈ O := (LocalField.mem_integers_map_iff_of_continuous ι hι a').mp
      (((S).normalizedAbs_le_one_iff_mem_integers _).mp hnew')
    exact himprove.not_ge (hmin ha')

#check CyclicInductionPrincipalUnitFactorStatement.{u,v}

end Langlands.BaseChange

import Langlands.BaseChange.Unitary.LangFixedPoints
import Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
import Langlands.LocalField.LocalFieldArithmetic
import Langlands.LocalField.RingEquivTransport
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! The valuative topology of the fraction field used for completed Frobenius. -/

noncomputable section

set_option autoImplicit false

open Filter Topology ValuativeRel
open scoped WithZero
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

theorem discreteValuation_surjective_of_uniformizer {K : Type*} [Field K]
    {v : Valuation K ℤᵐ⁰} {π : K} (hπ : v π = WithZero.exp (-1)) :
    Function.Surjective v := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, (v.map_zero).trans ha.symm⟩
  · refine ⟨π ^ (-WithZero.log a), ?_⟩
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simpa [zsmul_eq_mul] using WithZero.exp_log ha

private theorem hasBasis_discreteValuation {K : Type*} [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsValuativeTopology K] (v : Valuation K ℤᵐ⁰) [v.Compatible]
    (hv : Function.Surjective v) (x : K) :
    (𝓝 x).HasBasis (fun γ : ℤᵐ⁰ => γ ≠ 0) (fun γ => {y : K | v (y - x) < γ}) := by
  have hvlt (a b : K) : v a < v b ↔ valuation K a < valuation K b := by
    rw [← not_le, ← not_le, ← Valuation.Compatible.vle_iff_le (v := v),
      ← Valuation.Compatible.vle_iff_le (v := valuation K)]
  refine (IsValuativeTopology.hasBasis_nhds' x).to_hasBasis ?_ ?_
  · intro γ hγ
    obtain ⟨a, ha⟩ := valuation_surjective γ
    have ha0 : a ≠ 0 := (valuation K).ne_zero_iff.mp (ha.symm ▸ hγ)
    refine ⟨v a, v.ne_zero_iff.mpr ha0, fun y hy => ?_⟩
    exact ha ▸ (hvlt (y - x) a).mp hy
  · intro γ hγ
    obtain ⟨a, ha⟩ := hv γ
    have ha0 : a ≠ 0 := v.ne_zero_iff.mp (ha.symm ▸ hγ)
    refine ⟨valuation K a, (valuation K).ne_zero_iff.mpr ha0, fun y hy => ?_⟩
    exact ha ▸ (hvlt (y - x) a).mpr hy

/-- An embedding that preserves two surjective discrete valuations induces the field topology. -/
theorem isEmbedding_of_discreteValuation_map {K L : Type*} [Field K] [Field L]
    [TopologicalSpace K] [TopologicalSpace L] [ValuativeRel K] [ValuativeRel L]
    [IsValuativeTopology K] [IsValuativeTopology L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) [v.Compatible] [w.Compatible]
    (hv : Function.Surjective v) (hw : Function.Surjective w) (f : K →+* L)
    (hf : ∀ a, w (f a) = v a) : IsEmbedding f := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, f.injective⟩
  apply (hasBasis_discreteValuation v hv x).eq_of_same_basis
  simpa only [Set.preimage_ofPred_eq, ← map_sub, hf] using
    (hasBasis_discreteValuation w hw (f x)).comap f

/-- A field embedding compatible with discrete valuative orders induces the field topology. -/
theorem isEmbedding_of_discreteValuation_comap {K L : Type*} [Field K] [Field L]
    [TopologicalSpace K] [TopologicalSpace L] [ValuativeRel K] [ValuativeRel L]
    [IsValuativeTopology K] [IsValuativeTopology L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) [v.Compatible] [w.Compatible]
    (hv : Function.Surjective v) (hw : Function.Surjective w) (f : K →+* L)
    (hf : (w.comap f).IsEquiv v) : IsEmbedding f := by
  have hlt (a b : K) : w (f a) < w (f b) ↔ v a < v b := by
    rw [← not_le, ← not_le]
    exact not_congr (hf b a)
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
  have hπ0 : π ≠ 0 := v.ne_zero_iff.mp (by rw [hπ]; simp)
  have hπ' : w (f π) < 1 := by simpa using (hlt π 1).mpr (by rwa [hπ, map_one])
  have hwπ0 : w (f π) ≠ 0 := w.ne_zero_iff.mpr ((map_ne_zero f).mpr hπ0)
  have hlog : WithZero.log (w (f π)) ≤ -1 := by
    rw [← WithZero.exp_log hwπ0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hπ'
    omega
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, f.injective⟩
  apply (hasBasis_discreteValuation v hv x).eq_of_same_basis
  refine ((hasBasis_discreteValuation w hw (f x)).comap f).to_hasBasis ?_ ?_
  · intro γ hγ
    let r : ℤ := max 1 (1 - WithZero.log γ)
    have hr : r * WithZero.log (w (f π)) < WithZero.log γ := by
      have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ r by dsimp [r]; omega)
      simp only [mul_neg_one] at h
      dsimp [r] at h ⊢
      omega
    refine ⟨v (π ^ r), v.ne_zero_iff.mpr (zpow_ne_zero _ hπ0), fun y hy => ?_⟩
    change w (f y - f x) < γ
    rw [← map_sub]
    refine ((hlt (y - x) (π ^ r)).mpr hy).trans ?_
    rw [map_zpow₀, map_zpow₀, ← WithZero.exp_log hwπ0, ← WithZero.exp_zsmul,
      ← WithZero.exp_log hγ, WithZero.exp_lt_exp, zsmul_eq_mul]
    exact hr
  · intro γ hγ
    obtain ⟨a, ha⟩ := hv γ
    have ha0 : a ≠ 0 := v.ne_zero_iff.mp (ha.symm ▸ hγ)
    refine ⟨w (f a), w.ne_zero_iff.mpr ((map_ne_zero f).mpr ha0), fun y hy => ?_⟩
    change w (f y - f x) < w (f a) at hy
    rw [← map_sub] at hy
    exact ha ▸ (hlt (y - x) a).mp hy

/-- The normalized valuation of a local field defines its valuative order. -/
theorem discreteValuation_compatible (K : Type*) [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] :
    (LocalFieldData.ofInstances K).discreteValuation.Compatible :=
  ⟨fun a b => (Valuation.Compatible.vle_iff_le (v := valuation K) a b).trans
    (OrderIsoClass.map_le_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).symm⟩

section FixedField

variable {B : Type*} [Field B] [TopologicalSpace B] [ValuativeRel B] [IsNonarchimedeanLocalField B]
variable (c : B ≃+* B)

private abbrev fixedFieldValuation : Valuation (fixedField c) ℤᵐ⁰ :=
  (LocalFieldData.ofInstances B).discreteValuation.comap (fixedField c).subtype

/-- Give the fixed subfield its restricted valuation and topology when it
contains a uniformizer. -/
def fixedFieldLocalData (hc : Continuous c)
    (hπ : ∃ π : fixedField c, fixedFieldValuation c π = WithZero.exp (-1)) :
    LocalFieldData (fixedField c) := by
  let F := fixedField c
  let v := fixedFieldValuation c
  let w := (LocalFieldData.ofInstances B).discreteValuation
  letI : ValuativeRel F := ValuativeRel.ofValuation v
  letI : TopologicalSpace F := (valuation F).subgroups_basis.topology
  let : v.Compatible := Valuation.Compatible.ofValuation _
  let : w.Compatible := discreteValuation_compatible B
  have hv : Function.Surjective v :=
    discreteValuation_surjective_of_uniformizer hπ.choose_spec
  have hcoe : IsEmbedding (F.subtype : F → B) :=
    isEmbedding_of_discreteValuation_map v w hv
      (LocalFieldData.ofInstances B).discreteValuation_surjective F.subtype fun _ => rfl
  have hc' : IsClosed (Set.range (F.subtype : F → B)) := by
    rw [show Set.range (F.subtype : F → B) = {x | c x = x} from by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩]
    exact isClosed_eq hc continuous_id
  let : LocallyCompactSpace F := (IsClosedEmbedding.mk hcoe hc').locallyCompactSpace
  let : ValuativeRel.IsNontrivial F := (ValuativeRel.isNontrivial_iff_isNontrivial v).mpr
    ((Valuation.isNontrivial_iff_exists_lt_one v).mpr
      ⟨hπ.choose, v.ne_zero_iff.mp (by
        rw [show v hπ.choose = WithZero.exp (-1) from hπ.choose_spec]
        simp), by
        rw [show v hπ.choose = WithZero.exp (-1) from hπ.choose_spec, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by decide : (-1 : ℤ) < 0)⟩)
  let : IsNonarchimedeanLocalField F := {}
  exact LocalFieldData.ofInstances F

theorem fixedFieldLocalData_discreteValuation (hc : Continuous c)
    (hπ : ∃ π : fixedField c, fixedFieldValuation c π = WithZero.exp (-1)) :
    (fixedFieldLocalData c hc hπ).discreteValuation = fixedFieldValuation c := by
  let T := fixedFieldLocalData c hc hπ
  let : TopologicalSpace (fixedField c) := T.topology
  let : ValuativeRel (fixedField c) := T.valuativeRel
  let : IsNonarchimedeanLocalField (fixedField c) := T.localField
  let : (fixedFieldValuation c).Compatible := Valuation.Compatible.ofValuation _
  let : T.discreteValuation.Compatible :=
    @discreteValuation_compatible (fixedField c) _ T.topology T.valuativeRel T.localField
  apply LocalField.valuation_eq_of_isEquiv_of_surjective ?_
    T.discreteValuation_surjective
    (discreteValuation_surjective_of_uniformizer hπ.choose_spec)
  intro a b
  exact ((Valuation.Compatible.vle_iff_le (v := T.discreteValuation) a b).symm).trans
    (Valuation.Compatible.vle_iff_le (v := fixedFieldValuation c) a b)

theorem fixedFieldLocalData_isEmbedding (hc : Continuous c)
    (hπ : ∃ π : fixedField c, fixedFieldValuation c π = WithZero.exp (-1)) :
    letI := (fixedFieldLocalData c hc hπ).topology
    IsEmbedding ((fixedField c).subtype : fixedField c → B) := by
  let T := fixedFieldLocalData c hc hπ
  let : TopologicalSpace (fixedField c) := T.topology
  let : ValuativeRel (fixedField c) := T.valuativeRel
  let : IsNonarchimedeanLocalField (fixedField c) := T.localField
  let : T.discreteValuation.Compatible :=
    @discreteValuation_compatible (fixedField c) _ T.topology T.valuativeRel T.localField
  let : (LocalFieldData.ofInstances B).discreteValuation.Compatible :=
    discreteValuation_compatible B
  refine isEmbedding_of_discreteValuation_map T.discreteValuation
    (LocalFieldData.ofInstances B).discreteValuation T.discreteValuation_surjective
    (LocalFieldData.ofInstances B).discreteValuation_surjective (fixedField c).subtype ?_
  intro x
  rw [fixedFieldLocalData_discreteValuation c hc hπ]
  rfl

end FixedField

section FractionField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

/-- The discrete valuation associated to the completed integer ring. -/
def frobeniusCompletionValuation : Valuation (FractionRing (Integers F)) ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal (Integers F)).valuation _

@[instance_reducible]
def frobeniusCompletionValuativeRel : ValuativeRel (FractionRing (Integers F)) :=
  ValuativeRel.ofValuation (frobeniusCompletionValuation F)

@[instance_reducible]
def frobeniusCompletionTopology : TopologicalSpace (FractionRing (Integers F)) :=
  letI := frobeniusCompletionValuativeRel F
  (valuation _).subgroups_basis.topology

theorem frobeniusCompletion_isValuativeTopology :
    letI := frobeniusCompletionValuativeRel F
    letI := frobeniusCompletionTopology F
    IsValuativeTopology (FractionRing (Integers F)) := by
  let := frobeniusCompletionValuativeRel F
  let := frobeniusCompletionTopology F
  exact ValuativeRel.isValuativeTopology _

theorem frobeniusCompletionValuation_surjective :
    Function.Surjective (frobeniusCompletionValuation F) :=
  (IsDiscreteValuationRing.maximalIdeal (Integers F)).valuation_surjective _

/-- The valuation ring in the fraction field is the image of the completed integers. -/
theorem frobeniusCompletionValuation_le_one (x : FractionRing (Integers F)) :
    frobeniusCompletionValuation F x ≤ 1 ↔ x ∈ Set.range (algebraMap (Integers F) _) := by
  constructor
  · exact IsDiscreteValuationRing.exists_lift_of_le_one
  · rintro ⟨a, rfl⟩
    exact (IsDiscreteValuationRing.maximalIdeal (Integers F)).valuation_le_one a

omit [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)] in
/-- Frobenius on the fraction field extends the automorphism of the completed integers. -/
theorem fractionArithmeticFrobenius_algebraMap (x : Integers F) :
    fractionArithmeticFrobenius F (algebraMap (Integers F) _ x) =
      algebraMap (Integers F) _ (arithmeticFrobenius F x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem frobeniusCompletionValuation_frobenius (x : FractionRing (Integers F)) :
    frobeniusCompletionValuation F (fractionArithmeticFrobenius F x) =
      frobeniusCompletionValuation F x := by
  let v := frobeniusCompletionValuation F
  let φ := fractionArithmeticFrobenius F
  have h : (v.comap φ.toRingHom).IsEquiv v :=
    Valuation.isEquiv_of_val_le_one fun y => by
      change v (φ y) ≤ 1 ↔ v y ≤ 1
      rw [frobeniusCompletionValuation_le_one, frobeniusCompletionValuation_le_one]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨(arithmeticFrobenius F).symm a, φ.injective ?_⟩
        rw [fractionArithmeticFrobenius_algebraMap, (arithmeticFrobenius F).apply_symm_apply, ha]
      · rintro ⟨a, rfl⟩
        exact ⟨arithmeticFrobenius F a, (fractionArithmeticFrobenius_algebraMap F a).symm⟩
  exact congrArg (fun w : Valuation (FractionRing (Integers F)) ℤᵐ⁰ => w x)
    (LocalField.valuation_eq_of_isEquiv_of_surjective h
      ((frobeniusCompletionValuation_surjective F).comp φ.surjective)
      (frobeniusCompletionValuation_surjective F))

/-- Frobenius is continuous on the fraction field of the completed integers. -/
theorem continuous_fractionArithmeticFrobenius :
    letI := frobeniusCompletionTopology F
    Continuous (fractionArithmeticFrobenius F) := by
  let := frobeniusCompletionValuativeRel F
  let := frobeniusCompletionTopology F
  let : IsValuativeTopology (FractionRing (Integers F)) := frobeniusCompletion_isValuativeTopology F
  let v := frobeniusCompletionValuation F
  let : v.Compatible := Valuation.Compatible.ofValuation _
  exact (isEmbedding_of_discreteValuation_map v v
    (frobeniusCompletionValuation_surjective F) (frobeniusCompletionValuation_surjective F)
    (fractionArithmeticFrobenius F).toRingHom (frobeniusCompletionValuation_frobenius F)).continuous

end FractionField

end Langlands.BaseChange.Unitary

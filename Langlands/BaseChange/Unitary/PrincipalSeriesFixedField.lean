import Langlands.BaseChange.Unitary.PrincipalSeriesResidueDegrees
import Langlands.BaseChange.Unitary.PrincipalSeriesUnitaryThree
import Langlands.BaseChange.Unitary.PrincipalSeriesInertBlock

/-! # Integral parameters in unramified quadratic coefficient fields

See `PrincipalSeriesFixedField.md`.
-/

noncomputable section

set_option autoImplicit false

open ValuativeRel IsLocalRing Langlands.ClassFieldTheory.Local
open scoped WithZero

namespace Langlands.BaseChange.Unitary

namespace UnramifiedFixedFieldParameter

private theorem exists_square_outside {k l : Type*} [Field k] [Field l] [Finite k] [Finite l]
    (f : k →+* l) (h : Nat.card l = Nat.card k ^ 2) : ∃ a : l, ∀ b : k, f b ≠ a ^ 2 := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := lˣ)
  refine ⟨a, fun b hb => ?_⟩
  have hb₀ : b ≠ 0 := fun h' => by
    rw [h', map_zero] at hb
    exact (pow_ne_zero 2 a.ne_zero) hb.symm
  have he : Units.map f.toMonoidHom (Units.mk0 b hb₀) = a ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hb
  have hp : a ^ (2 * Nat.card kˣ) = 1 := by
    rw [pow_mul, ← he, ← map_pow, pow_card_eq_one', map_one]
  have hn := orderOf_le_of_pow_eq_one (by have := Nat.card_pos (α := kˣ); omega) hp
  rw [ha, Nat.card_units, Nat.card_units, h] at hn
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have : 2 * (Nat.card k - 1) < Nat.card k ^ 2 - 1 := by
    have : 2 * Nat.card k < Nat.card k ^ 2 + 1 := by nlinarith
    omega
  exact this.not_ge hn

variable {B : Type*} [Field B] [TopologicalSpace B] [ValuativeRel B]
  [IsNonarchimedeanLocalField B] (c : B ≃+* B) (hc : Continuous c)
  (hcc : ∀ x, c (c x) = x) (hu : IsUnramifiedQuadratic (LocalFieldData.ofInstances B) c)

include hc hcc hu in
/-- An integral lift of a residue generator differs from its conjugate by a unit. -/
theorem exists_sub_conj_unit : ∃ x : B, x ∈ (valuation B).integer ∧
    x - c x ≠ 0 ∧ x - c x ∈ (valuation B).integer ∧ (x - c x)⁻¹ ∈ (valuation B).integer := by
  let K := fixedField c
  let T := fixedFieldLocalData c hc hu.2
  let _ : TopologicalSpace K := T.topology
  let _ : ValuativeRel K := T.valuativeRel
  let _ : IsNonarchimedeanLocalField K := T.localField
  have hcont : Continuous (algebraMap K B) := (fixedFieldLocalData_isEmbedding c hc hu.2).continuous
  let _ := LocalField.valuativeExtension_of_continuous hcont
  obtain ⟨a, ha⟩ := exists_square_outside (algebraMap (𝓀[K]) (𝓀[B]))
    (residueCardinality_fixedField_sq c hc hu)
  obtain ⟨x, hx⟩ := residue_surjective (R := 𝒪[B]) a
  let y : 𝒪[B] := ⟨c x, (LocalField.mem_integers_map_iff_of_continuous c.toRingHom hc x).mpr
    x.property⟩
  let t : K := ⟨(x : B) * c x, show c ((x : B) * c x) = (x : B) * c x by
    rw [map_mul, hcc, mul_comm]⟩
  let z : 𝒪[K] := ⟨t, (LocalField.mem_integers_map_iff_of_continuous (algebraMap K B) hcont t).mp
    ((x * y).property)⟩
  have hz : algebraMap (𝒪[K]) (𝒪[B]) z = x * y := rfl
  have hd : IsUnit (x - y) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
    intro he
    apply ha (residue (𝒪[K]) z)
    change residue (𝒪[B]) (algebraMap (𝒪[K]) (𝒪[B]) z) = a ^ 2
    rw [hz, map_mul, ← he, hx, pow_two]
  have hv := ((Valuation.integer.integers (valuation B)).isUnit_iff_valuation_eq_one).mp hd
  change valuation B ((x : B) - c x) = 1 at hv
  have hne : (x : B) - c x ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  refine ⟨x, x.property, hne, (x - y).property, ?_⟩
  change valuation B ((x : B) - c x)⁻¹ ≤ 1
  rw [map_inv₀, hv, inv_one]

/-- An unramified quadratic automorphism supplies integral skew and trace-one parameters
for the two middle rank-one integrals. -/
def ofQuadratic :
    let T := fixedFieldLocalData c hc hu.2
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    UnramifiedFixedFieldParameter B c (fixedField c) := by
  let K := fixedField c
  let T := fixedFieldLocalData c hc hu.2
  letI : TopologicalSpace K := T.topology
  letI : ValuativeRel K := T.valuativeRel
  letI : IsNonarchimedeanLocalField K := T.localField
  have he := fixedFieldLocalData_isEmbedding c hc hu.2
  have he' : Continuous (algebraMap K B) := he.continuous
  have ho (t : K) : FML.ord B (t : B) = FML.ord K t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have ht' : (t : B) ≠ 0 := fun h => ht (Subtype.ext h)
    have hv : FML.normalizedMultiplicativeValuation K t =
        FML.normalizedMultiplicativeValuation B (t : B) :=
      congrArg (fun w : Valuation K ℤᵐ⁰ => w t) (fixedFieldLocalData_discreteValuation c hc hu.2)
    rw [FML.ord_of_ne_zero B ht', FML.ord_of_ne_zero K ht, hv]
  have hs : Continuous c.symm := by
    have hc' : ⇑c.symm = ⇑c := funext fun x => c.injective ((c.apply_symm_apply x).trans (hcc x).symm)
    rw [hc']
    exact hc
  choose x hx hd hd₁ hd₂ using exists_sub_conj_unit c hc hcc hu
  let δ := x - c x
  have hδ : c δ = -δ := by rw [show δ = x - c x from rfl, map_sub, hcc, neg_sub]
  let t := x * δ⁻¹
  have ht : t + c t = 1 := by
    dsimp only [t]
    rw [map_mul, map_inv₀, hδ, inv_neg, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    exact mul_inv_cancel₀ hd
  let r : B →+ K := {
    toFun := fun y => ⟨t * y + c (t * y), show c (t * y + c (t * y)) = t * y + c (t * y) by
      rw [map_add, hcc, add_comm]⟩
    map_zero' := Subtype.ext (by change t * 0 + c (t * 0) = 0; simp)
    map_add' := fun a b => Subtype.ext (by
      change t * (a + b) + c (t * (a + b)) = (t * a + c (t * a)) + (t * b + c (t * b))
      rw [mul_add, map_add, add_add_add_comm]) }
  have hr (y : B) (hy : c y = y) : (r y : B) = y := by
    change t * y + c (t * y) = y
    rw [map_mul, hy, ← add_mul, ht, one_mul]
  exact {
    embed := K.subtype
    continuous_embed := he'
    conj_embed := fun y => y.property
    retract := r
    continuous_retract := he.continuous_iff.mpr
      ((continuous_const.mul continuous_id).add (hc.comp (continuous_const.mul continuous_id)))
    retract_embed := fun a => Subtype.ext (hr a a.property)
    embed_retract := hr
    embed_mem_integer := LocalField.mem_integers_map_iff_of_continuous (algebraMap K B) he'
    skew := δ
    skew_ne_zero := hd
    conj_skew := hδ
    skew_mem_integer := hd₁
    skew_inv_mem_integer := hd₂
    conj_conj := hcc
    ord_conj := LocalField.ord_map c hc hs
    ord_embed := ho
    traceOne := t
    traceOne_add_conj := ht
    traceOne_mem_integer := (valuation B).integer.mul_mem hx hd₂
    residueCardinality_eq := residueCardinality_fixedField_sq c hc hu }

end UnramifiedFixedFieldParameter
namespace UnramifiedUnitaryDatum

variable {n : ℕ} (U : UnramifiedUnitaryDatum n)

/-- The fixed field at a conjugation-fixed coefficient component with its local topology. -/
def fixedLocalData (w : U.W) (hw : U.bar w = w) : LocalFieldData (fixedField (U.fixedConj w hw)) :=
  fixedFieldLocalData (U.fixedConj w hw) (U.continuous_fixedConj w hw) (U.unramified w hw).2

/-- Integral parameters for the middle root groups at a fixed coefficient component. -/
def fixedParameters (w : U.W) (hw : U.bar w = w) :
    let T := U.fixedLocalData w hw
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    UnramifiedFixedFieldParameter (U.B w) (U.fixedConj w hw) (fixedField (U.fixedConj w hw)) :=
  UnramifiedFixedFieldParameter.ofQuadratic (U.fixedConj w hw) (U.continuous_fixedConj w hw)
    (U.fixedConj_fixedConj w hw) (U.unramified w hw)

end UnramifiedUnitaryDatum

end Langlands.BaseChange.Unitary

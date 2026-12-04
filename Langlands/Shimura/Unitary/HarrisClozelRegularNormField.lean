import Langlands.Shimura.Unitary.CMData
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-! # The quadratic field of a regular twisted norm -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.HarrisClozel

open NumberField Langlands.JacquetLanglands Langlands.TraceFormula
open scoped IsMulCommutative

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "a" => (s).twistedNorm δ

omit [NumberField E] [IsScalarTower E F A] [FiniteDimensional F A] [Algebra.IsCentral F A] in
private theorem commute_of_mem_normCentralizer (x : C) : Commute x.val (a).val := by
  exact ((s).mem_normCentralizer_iff δ x.val).mp x.2

omit [NumberField E] [IsScalarTower E F A] in
private theorem normCentralizer_mul_comm (hreg : IsRegular F A a) (x y : C) : x * y = y * x := by
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  by_cases hx : x.val = 0
  · rw [hx, zero_mul, mul_zero]
  by_cases hy : y.val = 0
  · rw [hy, zero_mul, mul_zero]
  let x' : divisionCentralizer a :=
    ⟨Units.mk0 x.val hx, by
      rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact (Commute.units_of_val (commute_of_mem_normCentralizer σ δ x)).eq⟩
  let y' : divisionCentralizer a :=
    ⟨Units.mk0 y.val hy, by
      rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact (Commute.units_of_val (commute_of_mem_normCentralizer σ δ y)).eq⟩
  exact congrArg (fun z : divisionCentralizer a => z.val.val)
    (divisionCentralizer_mul_comm F A hreg x' y')

omit [Algebra.IsCentral F A] in
/-- The norm centralizer is finite-dimensional over the field of the involution. -/
theorem regularNormCentralizer_finite : FiniteDimensional E C := by
  let : FiniteDimensional E A := FiniteDimensional.trans E F A
  exact FiniteDimensional.of_injective (C).val.toLinearMap Subtype.val_injective

omit [NumberField E] [IsScalarTower E F A] [FiniteDimensional F A] [Algebra.IsCentral F A] in
private theorem inv_mem_normCentralizer (x : C) : (x.val)⁻¹ ∈ C := by
  rw [(s).mem_normCentralizer_iff δ]
  exact (commute_of_mem_normCentralizer σ δ x).inv_left₀

/-- The ordinary centralizer algebra of a regular twisted norm in the division algebra
is a field. Its ring operations are those of the subalgebra. -/
@[instance_reducible]
def regularNormCentralizerField (hreg : IsRegular F A a) : Field C :=
  { (C).toRing with
    mul_comm := normCentralizer_mul_comm σ δ hreg
    inv := fun x => ⟨(x.val)⁻¹, inv_mem_normCentralizer σ δ x⟩
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    mul_inv_cancel := fun x hx => Subtype.ext (mul_inv_cancel₀ fun h => hx (Subtype.ext h))
    inv_zero := Subtype.ext inv_zero
    nnqsmul := _
    qsmul := _ }

variable [hreg : Fact (IsRegular F A a)]

local instance : Field C := regularNormCentralizerField σ δ hreg.out
local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ

/-- The involution twisted by `δ` restricts to a field automorphism of the regular
norm centralizer. -/
def regularNormCentralizerConjugation : C ≃ₐ[E] C where
  toFun := (s).normCentralizerInvolution δ
  invFun := (s).normCentralizerInvolution δ
  left_inv := ((s).normCentralizerInvolution δ).involutive
  right_inv := ((s).normCentralizerInvolution δ).involutive
  map_mul' x y := (((s).normCentralizerInvolution δ).apply_mul x y).trans
    (normCentralizer_mul_comm σ δ hreg.out _ _)
  map_add' := ((s).normCentralizerInvolution δ).apply_add
  commutes' := ((s).normCentralizerInvolution δ).apply_algebraMap

set_option hygiene false in
local notation "c" => regularNormCentralizerConjugation σ δ

private theorem regularNormCentralizerConjugation_ne_one : c ≠ 1 := by
  intro h
  apply cmConjugation_ne_one E F
  ext k
  let kC : C := ⟨algebraMap F A k, by
    rw [(s).mem_normCentralizer_iff δ]
    exact Algebra.commutes k _⟩
  have hk := congrArg (fun t : C ≃ₐ[E] C => (t kC).val) h
  change δ.val * s (algebraMap F A k) * (δ⁻¹ : Aˣ).val = algebraMap F A k at hk
  rw [σ.onCenter, ← Algebra.commutes (cmConjugation E F k) δ.val, mul_assoc,
    Units.mul_inv, mul_one] at hk
  exact (algebraMap F A).injective hk

private theorem regularNormCentralizerConjugation_sq : c ^ 2 = 1 := by
  ext x
  rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]
  exact congrArg Subtype.val (((s).normCentralizerInvolution δ).involutive x)

/-- The fixed field of the restricted involution on the regular norm centralizer. -/
def regularNormFixedField : IntermediateField E C :=
  IntermediateField.fixedField (Subgroup.zpowers c)

set_option hygiene false in
local notation "C₀" => regularNormFixedField σ δ

theorem mem_regularNormFixedField (x : C) : x ∈ C₀ ↔ c x = x := by
  rw [regularNormFixedField, IntermediateField.mem_fixedField_iff]
  refine ⟨fun h => h c (Subgroup.mem_zpowers c), fun h f hf => ?_⟩
  have hle : Subgroup.zpowers c ≤ MulAction.stabilizer (C ≃ₐ[E] C) x :=
    Subgroup.zpowers_le.mpr ((MulAction.mem_stabilizer_iff).mpr h)
  exact (MulAction.mem_stabilizer_iff).mp (hle hf)

/-- The centralizer field is quadratic over its fixed field. -/
theorem regularNorm_isQuadraticExtension : Algebra.IsQuadraticExtension C₀ C := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine { finrank_eq_two' := ?_ }
  change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers c)) C = 2
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  exact orderOf_eq_prime (regularNormCentralizerConjugation_sq σ δ)
    (regularNormCentralizerConjugation_ne_one σ δ)

/-- The restricted field involution considered over its fixed field. -/
def regularNormConjugationOverFixedField : C ≃ₐ[C₀] C :=
  AlgEquiv.ofRingEquiv (f := (c).toRingEquiv) fun x =>
    (IntermediateField.mem_fixedField_iff (Subgroup.zpowers c) x.val).mp x.2 c
      (Subgroup.mem_zpowers c)

/-- On the regular norm centralizer field the involution over the fixed field
is the nonidentity automorphism. -/
theorem regularNormConjugationOverFixedField_ne_one :
    regularNormConjugationOverFixedField σ δ ≠ 1 := by
  intro h
  apply regularNormCentralizerConjugation_ne_one σ δ
  ext x
  exact congrArg (fun f : C ≃ₐ[C₀] C => ((f x : C) : A)) h

/-- The involution product on the centralizer is the quadratic field norm. -/
theorem regularNorm_fieldNorm (x : C) :
    algebraMap C₀ C (Algebra.norm C₀ x) = x * c x := by
  classical
  let : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
  let t := regularNormConjugationOverFixedField σ δ
  have ht : t ≠ 1 := regularNormConjugationOverFixedField_ne_one σ δ
  have hcard : Fintype.card (C ≃ₐ[C₀] C) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have huniv : (Finset.univ : Finset (C ≃ₐ[C₀] C)) = {1, t} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Finset.card_pair_eq_two_iff.mpr (Ne.symm ht), hcard]
  rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair (Ne.symm ht)]
  rfl

/-- The rational twisted centralizer of the regular unit is the group of
norm-one units in the quadratic extension. -/
def regularNormTwistedCentralizerEquiv :
    twistedCentralizer (s).inverseUnits δ ≃* (Units.map (Algebra.norm C₀ (S := C))).ker := by
  refine ((s).twistedCentralizerUnitaryEquiv δ).trans (MulEquiv.subgroupCongr ?_)
  ext x
  rw [((s).normCentralizerInvolution δ).mem_unitary_iff, MonoidHom.mem_ker]
  have hn := regularNorm_fieldNorm σ δ x.val
  constructor
  · intro hx
    apply Units.ext
    apply (algebraMap C₀ C).injective
    change algebraMap C₀ C (Algebra.norm C₀ x.val) = algebraMap C₀ C 1
    rw [map_one, hn]
    exact hx
  · intro hx
    have hv := congrArg (fun z : C₀ˣ => algebraMap C₀ C z.val) hx
    change algebraMap C₀ C (Algebra.norm C₀ x.val) = algebraMap C₀ C 1 at hv
    rw [map_one, hn] at hv
    exact hv

set_option hygiene false in
local notation "norm" => Units.map (Algebra.norm C₀ (S := C))

/-- Fixed-field units mapped to the units of the original division algebra. -/
def regularNormFixedUnitsVal : C₀ˣ →* Aˣ :=
  ((s).normCentralizerUnitsVal δ).comp (Units.map (algebraMap C₀ C).toMonoidHom)

set_option hygiene false in
local notation "inc" => regularNormFixedUnitsVal σ δ

private theorem regularNormFixedUnitsVal_injective : Function.Injective inc :=
  ((s).normCentralizerUnitsVal_injective δ).comp
    (Units.map_injective (algebraMap C₀ C).injective)

private theorem regularNormFixedUnitsVal_twistLinear (k : C₀ˣ) :
    (s).twistLinear δ (inc k).val = (inc k).val :=
  congrArg Subtype.val ((mem_regularNormFixedField σ δ k.val.val).mp k.val.2)

private theorem regularNormFixedUnitsVal_norm (x : Cˣ) :
    inc (norm x) =
      δ * (s).units ((s).normCentralizerUnitsVal δ x) * δ⁻¹ * (s).normCentralizerUnitsVal δ x := by
  apply Units.ext
  have h := (regularNorm_fieldNorm σ δ x.val).trans
    (normCentralizer_mul_comm σ δ hreg.out x.val (c x.val))
  exact congrArg Subtype.val h

private theorem twistedNorm_fixedUnit_mul (k : C₀ˣ) : (s).twistedNorm (inc k * δ) = a :=
  ((s).twistedNorm_mul_left_eq_iff δ (inc k)).mpr (regularNormFixedUnitsVal_twistLinear σ δ k)

/-- A fibre of the regular norm is parameterized by units of the fixed field via
left multiplication of its chosen element. -/
def regularTwistedNormFibreEquiv : C₀ˣ ≃ {γ : Aˣ // (s).twistedNorm γ = a} := by
  let e (k : C₀ˣ) : {γ : Aˣ // (s).twistedNorm γ = a} :=
    ⟨inc k * δ, twistedNorm_fixedUnit_mul σ δ k⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro k l he
    exact regularNormFixedUnitsVal_injective σ δ (mul_right_cancel (congrArg Subtype.val he))
  · intro γ
    let b := γ.val * δ⁻¹
    have hb : b * δ = γ.val := by simp [b, mul_assoc]
    have hbfix : (s).twistLinear δ b.val = b.val := by
      apply ((s).twistedNorm_mul_left_eq_iff δ b).mp
      rw [hb]
      exact γ.2
    have hc : Commute b a :=
      Commute.units_of_val ((s).commute_twistedNorm_of_twistLinear_eq δ b.val hbfix)
    let bC := (s).normCentralizerUnitsOfCommute δ b hc
    let k : C₀ := ⟨bC.val, (mem_regularNormFixedField σ δ bC.val).mpr (Subtype.ext hbfix)⟩
    have hk : k ≠ 0 := by
      intro hz
      exact b.ne_zero (congrArg (fun w : C₀ => w.val.val) hz)
    refine ⟨Units.mk0 k hk, Subtype.ext ?_⟩
    change inc (Units.mk0 k hk) * δ = γ.val
    rw [show inc (Units.mk0 k hk) = b from Units.ext rfl, hb]

@[simp] theorem regularTwistedNormFibreEquiv_apply (k : C₀ˣ) :
    (regularTwistedNormFibreEquiv σ δ k).val = inc k * δ := rfl

/-- The rational twisted conjugacy relation in one regular norm fibre is equality
modulo the quadratic norm on fixed-field units. -/
theorem isTwistedConjugate_regularNormFibre_iff (k l : C₀ˣ) :
    IsTwistedConjugate ⊤ (s).inverseUnits (inc k * δ) (inc l * δ) ↔ k / l ∈ (norm).range := by
  have hC (x y : Aˣ) (hx : Commute x a) (hy : Commute y a) : Commute x y := by
    simpa only [(s).normCentralizerUnitsVal_ofCommute] using
      (Commute.all ((s).normCentralizerUnitsOfCommute δ x hx)
        ((s).normCentralizerUnitsOfCommute δ y hy)).map ((s).normCentralizerUnitsVal δ)
  have hquot : (inc k)⁻¹ * inc l = inc (l / k) := by
    rw [div_eq_mul_inv, mul_comm l, map_mul, map_inv]
  rw [(s).isTwistedConjugate_fixedUnit_mul_iff δ hC (inc k) (inc l)
    (regularNormFixedUnitsVal_twistLinear σ δ k) (regularNormFixedUnitsVal_twistLinear σ δ l),
    hquot]
  constructor
  · rintro ⟨x, hx, ht⟩
    let xC := (s).normCentralizerUnitsOfCommute δ x hx
    have hmap := regularNormFixedUnitsVal_norm σ δ xC
    rw [(s).normCentralizerUnitsVal_ofCommute] at hmap
    have he : inc (l / k) = (inc (norm xC))⁻¹ := ht.trans (congrArg Inv.inv hmap.symm)
    have hkl : l / k = (norm xC)⁻¹ := regularNormFixedUnitsVal_injective σ δ
      (by rw [map_inv]; exact he)
    exact ⟨xC, by simpa only [inv_div, inv_inv] using (congrArg Inv.inv hkl).symm⟩
  · rintro ⟨xC, hxC⟩
    let x := (s).normCentralizerUnitsVal δ xC
    have hx : Commute x a :=
      Commute.units_of_val (((s).mem_normCentralizer_iff δ xC.val.val).mp xC.val.2)
    have hmap := regularNormFixedUnitsVal_norm σ δ xC
    refine ⟨x, hx, ?_⟩
    rw [← hmap, hxC, ← map_inv, inv_div]

end Langlands.Shimura.HarrisClozel

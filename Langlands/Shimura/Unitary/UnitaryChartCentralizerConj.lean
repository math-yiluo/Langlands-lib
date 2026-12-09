import Langlands.Shimura.Unitary.UnitaryChartRegularConjugacy
import Langlands.Shimura.Unitary.SimilitudeCentralizerTwist

/-! # Conjugation of the regular ordinary and twisted unitary centralizers -/

noncomputable section

open NumberField
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange KottwitzLocal KottwitzUnramified Langlands.Global.AdelicFunctoriality

section InnerConjugation

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

local notation "Ad" => unitConjugationAlgEquiv (F := R)

theorem unitConjugation_mul_apply (k l : Sˣ) (z : S) :
    Ad (k * l) z = Ad k (Ad l z) := by
  simp only [unitConjugationAlgEquiv_apply, mul_inv_rev, Units.val_mul, mul_assoc]

theorem unitConjugation_eq_self_iff (k : Sˣ) (z : S) :
    Ad k z = z ↔ Commute k.val z :=
  k.mul_inv_eq_iff_eq_mul

theorem unitConjugation_val (k u : Sˣ) : Ad k u.val = (MulAut.conj k u).val := rfl

theorem commute_unitConjugation_iff (k : Sˣ) (x y : S) :
    Commute (Ad k x) (Ad k y) ↔ Commute x y := by
  simp only [Commute, SemiconjBy, ← map_mul, (Ad k).injective.eq_iff]

variable (σ : AlgebraInvolution R S)

private theorem involution_unitConjugation (k : Sˣ) (z : S) :
    σ (Ad k z) = Ad (σ.units k)⁻¹ (σ z) := by
  simp only [unitConjugationAlgEquiv_apply, AlgebraInvolution.apply_mul,
    ← AlgebraInvolution.units_val, AlgebraInvolution.units_inv, inv_inv, mul_assoc]

/-- If the original and the twisted involution invert the two conjugate units, conjugation
intertwines their restrictions to the commutants, provided the reference commutant is
commutative. -/
theorem twistLinear_unitConjugation {u k d : Sˣ}
    (hu : σ u.val = (u⁻¹ : Sˣ).val)
    (hv : σ.twistLinear d (MulAut.conj k u).val = ((MulAut.conj k u)⁻¹ : Sˣ).val)
    (hc : ∀ {a b : S}, Commute u.val a → Commute u.val b → Commute a b)
    {z : S} (hz : Commute u.val z) :
    σ.twistLinear d (Ad k z) = Ad k (σ z) := by
  let q := k⁻¹ * d * (σ.units k)⁻¹
  have hq_mul : d * (σ.units k)⁻¹ = k * q := by
    rw [show q = k⁻¹ * (d * (σ.units k)⁻¹) by simp only [q, mul_assoc],
      mul_inv_cancel_left]
  have hform (x : S) : σ.twistLinear d (Ad k x) = Ad k (Ad q (σ x)) := by
    change Ad d (σ (Ad k x)) = _
    rw [involution_unitConjugation, ← unitConjugation_mul_apply, hq_mul,
      unitConjugation_mul_apply]
  have hq : Commute q.val (u⁻¹ : Sˣ).val := by
    apply (unitConjugation_eq_self_iff (R := R) _ _).mp
    apply (Ad k).injective
    rw [← hu, ← hform, unitConjugation_val, hv, hu, unitConjugation_val, map_inv]
  have hsz : Commute u.val (σ z) := by
    have h := congrArg σ hz.eq
    rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hu] at h
    exact Commute.units_inv_left_iff.mp h.symm
  have hqs : Commute q.val (σ z) :=
    hc (Commute.units_inv_right_iff.mp hq).symm hsz
  rw [hform, (unitConjugation_eq_self_iff (R := R) _ _).mpr hqs]

/-- On units the same restriction preserves the unitary equation. -/
theorem unitConjugation_unitary_iff {u k d y : Sˣ}
    (hu : σ u.val = (u⁻¹ : Sˣ).val)
    (hv : σ.twistLinear d (MulAut.conj k u).val = ((MulAut.conj k u)⁻¹ : Sˣ).val)
    (hc : ∀ {a b : S}, Commute u.val a → Commute u.val b → Commute a b) :
    (Commute (MulAut.conj k y) (MulAut.conj k u) ∧
      (MulAut.conj k y).val * σ.twistLinear d (MulAut.conj k y).val = 1) ↔
      (Commute y u ∧ y.val * σ y.val = 1) := by
  have hcomm : Commute (MulAut.conj k y) (MulAut.conj k u) ↔ Commute y u := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (MulAut.conj k).injective.eq_iff]
    rfl
  rw [hcomm]
  refine and_congr_right fun hy => ?_
  rw [← unitConjugation_val (R := R), twistLinear_unitConjugation σ hu hv hc hy.symm.units_val,
    ← map_mul]
  exact ⟨fun h => (Ad k).injective (h.trans (map_one (Ad k)).symm),
    fun h => (congrArg (Ad k) h).trans (map_one (Ad k))⟩

/-- The twisting equation on tangent vectors is the skew equation for the involution of the
norm commutant. -/
theorem twisted_tangent_equations (d : Sˣ) (z : S) :
    z * d.val + d.val * σ z = 0 ↔
      z + σ.twistLinear d z = 0 ∧ Commute (σ.twistedNorm d).val z := by
  have hskew : z * d.val + d.val * σ z = 0 ↔ z + σ.twistLinear d z = 0 := by
    constructor
    · intro h
      have hh := congrArg (· * (d⁻¹ : Sˣ).val) h
      simpa only [add_mul, mul_assoc, Units.mul_inv, mul_one, zero_mul,
        AlgebraInvolution.twistLinear_apply] using hh
    · intro h
      have hh := congrArg (· * d.val) h
      simpa only [add_mul, AlgebraInvolution.twistLinear_apply, mul_assoc, Units.inv_mul,
        mul_one, zero_mul] using hh
  rw [hskew]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  have hz : σ.twistLinear d z = -z := eq_neg_of_add_eq_zero_right h
  have hsq : σ.twistLinear d (σ.twistLinear d z) = Ad (σ.twistedNorm d) z := by
    change Ad d (σ (Ad d (σ z))) = Ad (d * (σ.units d)⁻¹) z
    rw [involution_unitConjugation, AlgebraInvolution.apply_apply, unitConjugation_mul_apply]
  have hh : σ.twistLinear d (σ.twistLinear d z) = z := by
    conv_lhs => arg 2; rw [hz]
    rw [map_neg, hz, neg_neg]
  exact (unitConjugation_eq_self_iff (R := R) _ _).mp (hsq.symm.trans hh)

/-- The trivial twist acts on the algebra by the original involution. -/
theorem twistLinear_one_eq (z : S) : σ.twistLinear 1 z = σ z := by
  simp [AlgebraInvolution.twistLinear_apply]

end InnerConjugation

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "F₀" => BaseField p
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "Ad" => unitConjugationAlgEquiv (F := F₀)
local notation "σ₀" => D.rationalInvolution.baseChange F₀

theorem unitaryUnit_injective : Function.Injective (unitaryUnit p D) := by
  exact Subtype.val_injective.comp (D.unitaryLocalPointsEquiv (rationalPrimePlace p)).injective

theorem chartUnit_injective
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) :
    Function.Injective (chartUnit c) := by
  intro x y heq
  apply unitaryUnit_injective
  simpa only [linearUnit_chartUnit] using congrArg (linearUnit c) heq

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

theorem chartConjugation_unit {x y : UnitaryPoints p D} {h : LinearPoints K n p}
    (hh : h * chartUnit c x * h⁻¹ = chartUnit c y) :
    MulAut.conj (linearUnit c h) (unitaryUnit p D x) = unitaryUnit p D y := by
  simpa only [map_mul, map_inv, linearUnit_chartUnit, MulAut.conj_apply] using
    congrArg (linearUnit c) hh

theorem chartConjugation_norm {x : UnitaryPoints p D} {h delta : LinearPoints K n p}
    (hh : h * chartUnit c x * h⁻¹ = twistedNorm c delta) :
    MulAut.conj (linearUnit c h) (unitaryUnit p D x) =
      (σ₀).twistedNorm (linearUnit c delta) := by
  simpa only [map_mul, map_inv, linearUnit_chartUnit, linearUnit_twistedNorm,
    MulAut.conj_apply] using congrArg (linearUnit c) hh

variable {u : UnitaryPoints p D} (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable)

include hreg in
/-- Chart conjugation identifies the two ordinary skew commutants. -/
theorem unitaryTangent_conjugation_iff {x : UnitaryPoints p D} {h : LinearPoints K n p}
    (hh : h * chartUnit c u * h⁻¹ = chartUnit c x) (z : B) :
    IsUnitaryTangent p D (unitaryUnit p D x) (Ad (linearUnit c h) z) ↔
      IsUnitaryTangent p D (unitaryUnit p D u) z := by
  let k := linearUnit c h
  have hv := chartConjugation_unit c hh
  have hi : (σ₀).twistLinear 1 (MulAut.conj k (unitaryUnit p D u)).val =
      ((MulAut.conj k (unitaryUnit p D u))⁻¹ : Bˣ).val := by
    rw [show k = linearUnit c h from rfl, hv, twistLinear_one_eq]
    exact congrArg Units.val (unitaryUnit_units x)
  change ((_ + _ = 0) ∧ Commute (unitaryUnit p D x).val (Ad k z)) ↔
    (z + (σ₀) z = 0 ∧ Commute (unitaryUnit p D u).val z)
  rw [← hv, ← unitConjugation_val (R := F₀), commute_unitConjugation_iff]
  refine and_congr_left fun hz => ?_
  have he := twistLinear_unitConjugation (σ₀) (congrArg Units.val (unitaryUnit_units u)) hi
    (commute_of_chart_regular c hreg) hz
  simp only [twistLinear_one_eq] at he
  rw [he, ← map_add]
  exact ⟨fun h => (Ad k).injective (h.trans (map_zero (Ad k)).symm),
    fun h => (congrArg (Ad k) h).trans (map_zero (Ad k))⟩

include hreg in
/-- Chart conjugation identifies the ordinary tangent space and the twisted tangent space
at a point with conjugate norm. -/
theorem twistedTangent_conjugation_iff {h delta : LinearPoints K n p}
    (hh : h * chartUnit c u * h⁻¹ = twistedNorm c delta) (z : B) :
    IsTwistedTangent p D (linearUnit c delta) (Ad (linearUnit c h) z) ↔
      IsUnitaryTangent p D (unitaryUnit p D u) z := by
  let k := linearUnit c h
  let d := linearUnit c delta
  have hv := chartConjugation_norm c hh
  have hi : (σ₀).twistLinear d (MulAut.conj k (unitaryUnit p D u)).val =
      ((MulAut.conj k (unitaryUnit p D u))⁻¹ : Bˣ).val := by
    rw [show k = linearUnit c h from rfl, hv]
    exact (σ₀).twistLinear_twistedNorm d
  change _ * d.val + d.val * (σ₀) (Ad k z) = 0 ↔
    z + (σ₀) z = 0 ∧ Commute (unitaryUnit p D u).val z
  rw [twisted_tangent_equations, ← hv, ← unitConjugation_val (R := F₀),
    commute_unitConjugation_iff]
  refine and_congr_left fun hz => ?_
  change Ad k z + (σ₀).twistLinear d (Ad k z) = 0 ↔ z + (σ₀) z = 0
  rw [twistLinear_unitConjugation (σ₀) (congrArg Units.val (unitaryUnit_units u)) hi
      (commute_of_chart_regular c hreg) hz,
    ← map_add]
  exact ⟨fun h => (Ad k).injective (h.trans (map_zero (Ad k)).symm),
    fun h => (congrArg (Ad k) h).trans (map_zero (Ad k))⟩

/-- A linear equivalence that identifies two tangent predicates carries a basis to a basis. -/
theorem tangentBasis_map_iff {P Q : B → Prop} (e : B ≃ₗ[F₀] B)
    (he : ∀ z, Q (e z) ↔ P z) {d : ℕ} (b : Fin d → B) :
    IsTangentBasis Q (fun i => e (b i)) ↔ IsTangentBasis P b := by
  unfold IsTangentBasis
  simp only [he]
  refine and_congr_right fun _ => ?_
  have hsum (z : B) (a : Fin d → F₀) :
      e z = ∑ i, a i • e (b i) ↔ z = ∑ i, a i • b i := by
    have hmap : e (∑ i, a i • b i) = ∑ i, a i • e (b i) := by
      simp only [map_sum, map_smul]
    rw [← hmap, e.injective.eq_iff]
  constructor
  · intro h z hz
    simpa only [hsum] using h (e z) ((he z).mpr hz)
  · intro h z hz
    obtain ⟨x, rfl⟩ := e.surjective z
    simpa only [hsum] using h x ((he x).mp hz)

/-- The Cayley relation is preserved by conjugation of the algebra element and the unit. -/
theorem isCayleyUnit_conjugation_iff (k r : Bˣ) (z : B) :
    IsCayleyUnit (Ad k z) (MulAut.conj k r) ↔ IsCayleyUnit z r := by
  let e := Ad k
  have hm : e (1 - (2 : F₀)⁻¹ • z) = 1 - (2 : F₀)⁻¹ • e z := by
    rw [map_sub, map_one, map_smul]
  have hp : e (1 + (2 : F₀)⁻¹ • z) = 1 + (2 : F₀)⁻¹ • e z := by
    rw [map_add, map_one, map_smul]
  unfold IsCayleyUnit
  change IsUnit (1 - (2 : F₀)⁻¹ • e z) ∧
      e r.val * (1 - (2 : F₀)⁻¹ • e z) = 1 + (2 : F₀)⁻¹ • e z ↔ _
  rw [← hm, ← hp, ← map_mul, e.injective.eq_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h.map e.toMonoidHom⟩
  have hh : IsUnit (e.symm (e (1 - (2 : F₀)⁻¹ • z))) := h.map e.symm.toMonoidHom
  simpa only [AlgEquiv.symm_apply_apply] using hh

end Langlands.Shimura.UnitaryFundamentalLemma

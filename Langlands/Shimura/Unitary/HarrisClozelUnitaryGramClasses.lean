import Langlands.Shimura.Unitary.HarrisClozelRegularGramObstruction
import Langlands.Shimura.Unitary.HarrisClozelAdelicNormObstruction

/-! # Gram classes of the unitary conjugates of a regular unitary element

Let `a = δ σ(δ)⁻¹` be a regular unitary twisted norm in a division algebra with an involution of
the second kind, with centralizer field `C` and the fixed field `C₀` of its involution. A unitary
conjugate `y⁻¹ a y` by an ambient unit `y` has the Gram value `y σ(y)` in `C₀`, and two such
conjugates are conjugate by a unitary unit exactly when the quotient of their Gram values is a
norm from `C`. The same holds after any extension of scalars. Over the adèles this attaches to
every adelic unitary conjugate a class of idèles of `C₀` modulo norms from `C`, which classifies
the adelic unitary conjugacy classes in the ambient class of `a`; by the Hasse norm theorem the
classes of rational points classify the rational ones. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open NumberField
open Langlands.Algebra Langlands.ClassFieldTheory.Global
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "a" => (s).twistedNorm δ
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "C₀" => regularNormFixedField σ δ
set_option hygiene false in
local notation "i₀" => regularNormFixedUnitsVal σ δ
set_option hygiene false in
local notation "nm" => Units.map (Algebra.norm C₀ (S := C))

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

section Rational

omit [NumberField E] [IsScalarTower E F A] in
private theorem centralizer_commute (x y : Aˣ) (hx : Commute x a) (hy : Commute y a) :
    Commute x y := by
  simpa only [(s).normCentralizerUnitsVal_ofCommute] using
    (Commute.all ((s).normCentralizerUnitsOfCommute δ x hx)
      ((s).normCentralizerUnitsOfCommute δ y hy)).map ((s).normCentralizerUnitsVal δ)

omit [NumberField E] [IsScalarTower E F A] in
private theorem fixedUnitsVal_injective : Function.Injective i₀ :=
  ((s).normCentralizerUnitsVal_injective δ).comp
    (Units.map_injective (algebraMap C₀ C).injective)

omit [NumberField E] [IsScalarTower E F A] in
private theorem fixedUnitsVal_commute (l : C₀ˣ) : Commute (i₀ l) a :=
  Commute.units_of_val (((s).mem_normCentralizer_iff δ _).mp (algebraMap C₀ C l.val).property)

omit [NumberField E] [IsScalarTower E F A] [FiniteDimensional F A] [Algebra.IsCentral F A] hreg in
private theorem centralizerUnitsVal_commute (x : Cˣ) : Commute ((s).normCentralizerUnitsVal δ x) a :=
  Commute.units_of_val (((s).mem_normCentralizer_iff δ _).mp x.val.property)

/-- For a unitary twisted norm, the quadratic norm of a centralizer unit `x` is its Gram value
`x σ(x)`. -/
theorem regularNormFixedUnitsVal_norm_eq_leftGram (ha : a ∈ (s).unitary) (x : Cˣ) :
    i₀ (nm x) = (s).leftGram ((s).normCentralizerUnitsVal δ x) := by
  have ht := (s).twistLinear_eq_apply_of_norm_mem_unitary δ (centralizer_commute σ δ) ha _
    (centralizerUnitsVal_commute σ δ x)
  apply Units.ext
  change ((algebraMap C₀ C (Algebra.norm C₀ x.val) : C) : A) = (x.val : A) * (s) (x.val : A)
  rw [regularNorm_fieldNorm]
  change (x.val : A) * (s).twistLinear δ (x.val : A) = (x.val : A) * (s) (x.val : A)
  exact congrArg ((x.val : A) * ·) ht

/-- **Rational Gram parameters.** If `y⁻¹ a y` is unitary, the Gram value `y σ(y)` is a unit of
the fixed field `C₀`. -/
theorem exists_regularNormFixedUnitsVal_eq_leftGram (ha : a ∈ (s).unitary) (y : Aˣ)
    (hy : y⁻¹ * a * y ∈ (s).unitary) : ∃ l : C₀ˣ, i₀ l = (s).leftGram y := by
  have hc : Commute ((s).leftGram y) a := ((s).conj_mem_unitary_iff_leftGram_commute ha y).mp hy
  let g := (s).normCentralizerUnitsOfCommute δ ((s).leftGram y) hc
  have hfix : regularNormCentralizerConjugation σ δ g.val = g.val := by
    apply Subtype.ext
    change (s).twistLinear δ ((s).leftGram y).val = ((s).leftGram y).val
    rw [(s).twistLinear_eq_apply_of_norm_mem_unitary δ (centralizer_commute σ δ) ha _ hc]
    exact congrArg Units.val ((s).units_leftGram y)
  have hmem : g.val ∈ C₀ := (mem_regularNormFixedField σ δ g.val).mpr hfix
  refine ⟨Units.mk0 ⟨g.val, hmem⟩ fun h => g.ne_zero (congrArg Subtype.val h), ?_⟩
  apply Units.ext
  rfl

/-- **Rational unitary conjugacy in an ambient class.** Let `y⁻¹ a y` and `y'⁻¹ a y'` be unitary
with Gram values `l` and `l'` in `C₀`. They are conjugate by a unitary unit exactly when `l' / l`
is a norm from `C`. -/
theorem isUnitaryConjugate_iff_div_mem_norm (ha : a ∈ (s).unitary) (y y' : Aˣ) (l l' : C₀ˣ)
    (hl : i₀ l = (s).leftGram y) (hl' : i₀ l' = (s).leftGram y') :
    IsTwistedConjugate (s).unitary (MonoidHom.id Aˣ) (y⁻¹ * a * y) (y'⁻¹ * a * y') ↔
      l' / l ∈ (nm).range := by
  rw [(s).unitaryConjugate_iff_leftGram_congr a y y']
  constructor
  · rintro ⟨c, hc, h⟩
    let cC := (s).normCentralizerUnitsOfCommute δ c hc
    have hn := regularNormFixedUnitsVal_norm_eq_leftGram σ δ ha cC
    rw [(s).normCentralizerUnitsVal_ofCommute] at hn
    have key : i₀ l' = i₀ (l * nm cC) := by
      rw [hl', h, _root_.map_mul, hn, ← hl, AlgebraInvolution.leftGram,
        (centralizer_commute σ δ c (i₀ l) hc (fixedUnitsVal_commute σ δ l)).eq, mul_assoc]
    refine ⟨cC, ?_⟩
    rw [fixedUnitsVal_injective σ δ key, mul_div_cancel_left]
  · rintro ⟨cC, hcC⟩
    have hc := centralizerUnitsVal_commute σ δ cC
    refine ⟨(s).normCentralizerUnitsVal δ cC, hc, ?_⟩
    have hn := regularNormFixedUnitsVal_norm_eq_leftGram σ δ ha cC
    have hl'' : l' = l * nm cC := by rw [hcC, mul_div_cancel]
    rw [← hl', hl'', _root_.map_mul, hn, ← hl, AlgebraInvolution.leftGram, ← mul_assoc,
      (centralizer_commute σ δ (i₀ l) _ (fixedUnitsVal_commute σ δ l) hc).eq]

end Rational

section BaseChange

variable (R : Type u) [CommRing R] [Algebra E R]

set_option hygiene false in
local notation "sR" => (s).baseChange R
set_option hygiene false in
local notation "αR" => regularNormTensorUnitsVal σ δ R
set_option hygiene false in
local notation "βR" => regularNormBaseChangeFixedUnitsVal σ δ R
set_option hygiene false in
local notation "NR" => tensorNormUnits C₀ C (C₀ ⊗[E] R)

private def tensorUnitsEquiv :
    (C ⊗[C₀] (C₀ ⊗[E] R))ˣ ≃* ((sR).normCentralizer (baseChangeUnit R δ))ˣ :=
  Units.mapEquiv (((regularNormTensorTowerEquiv σ δ R).toMulEquiv).trans
    (normCentralizerBaseChangeEquiv R (s) δ).toMulEquiv)

private theorem tensorUnitsVal_eq (z : (C ⊗[C₀] (C₀ ⊗[E] R))ˣ) :
    αR z = (sR).normCentralizerUnitsVal (baseChangeUnit R δ) (tensorUnitsEquiv σ δ R z) := rfl

private theorem exists_tensorUnitsVal (x : (R ⊗[E] A)ˣ)
    (hx : Commute x ((sR).twistedNorm (baseChangeUnit R δ))) :
    ∃ z : (C ⊗[C₀] (C₀ ⊗[E] R))ˣ, αR z = x := by
  refine ⟨(tensorUnitsEquiv σ δ R).symm
    ((sR).normCentralizerUnitsOfCommute (baseChangeUnit R δ) x hx), ?_⟩
  rw [tensorUnitsVal_eq, MulEquiv.apply_symm_apply, (sR).normCentralizerUnitsVal_ofCommute]

private theorem tensorUnitsVal_injective : Function.Injective αR := by
  intro z w h
  rw [tensorUnitsVal_eq, tensorUnitsVal_eq] at h
  exact (tensorUnitsEquiv σ δ R).injective ((sR).normCentralizerUnitsVal_injective _ h)

private theorem fixedTensorUnitsVal_injective : Function.Injective βR :=
  fun _ _ h => scalarTensorUnit_injective (K := C₀) (L := C) (R := C₀ ⊗[E] R)
    (tensorUnitsVal_injective σ δ R h)

/-- **Gram parameters after extension of scalars.** If `x⁻¹ a x` is unitary over `R`, the Gram
value `x σ(x)` is a unit of `C₀ ⊗_E R`. -/
theorem exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram (ha : a ∈ (s).unitary)
    (x : (R ⊗[E] A)ˣ) (hx : x⁻¹ * baseChangeUnit R a * x ∈ (sR).unitary) :
    ∃ k : (C₀ ⊗[E] R)ˣ, βR k = (sR).leftGram x := by
  have haR := regularNormBaseChange_mem_unitary σ δ R ha
  rw [← twistedNorm_baseChange] at hx
  exact exists_regularNormBaseChangeFixedUnitsVal_of_unitary σ δ R ha _
    (((sR).conj_mem_unitary_iff_leftGram_commute haR x).mp hx) ((sR).units_leftGram x)

/-- **Unitary conjugacy in an ambient class after extension of scalars.** Let `x⁻¹ a x` and
`x'⁻¹ a x'` be unitary over `R`, with Gram values `k` and `k'` in `C₀ ⊗_E R`. They are conjugate
by a unitary unit exactly when `k' / k` is a norm from `C ⊗_{C₀} (C₀ ⊗_E R)`. -/
theorem isUnitaryConjugate_baseChange_iff_div_mem_norm (ha : a ∈ (s).unitary)
    (x x' : (R ⊗[E] A)ˣ) (k k' : (C₀ ⊗[E] R)ˣ)
    (hk : βR k = (sR).leftGram x) (hk' : βR k' = (sR).leftGram x') :
    IsTwistedConjugate (sR).unitary (MonoidHom.id (R ⊗[E] A)ˣ)
        (x⁻¹ * baseChangeUnit R a * x) (x'⁻¹ * baseChangeUnit R a * x') ↔
      k' / k ∈ (NR).range := by
  rw [← twistedNorm_baseChange, (sR).unitaryConjugate_iff_leftGram_congr]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨z, rfl⟩ := exists_tensorUnitsVal σ δ R c hc
    have hn := regularNormBaseChangeFixedUnitsVal_norm_of_unitary σ δ R ha z
    have key : βR k' = βR (k * NR z) := by
      rw [hk', h, _root_.map_mul, hn, ← hk,
        (regularNormTensorUnitsVal_commute_fixedUnit σ δ R z k).eq, mul_assoc]
    refine ⟨z, ?_⟩
    rw [fixedTensorUnitsVal_injective σ δ R key]
    exact (mul_div_cancel_left k _).symm
  · rintro ⟨z, hz⟩
    refine ⟨αR z, regularNormTensorUnitsVal_commute σ δ R z, ?_⟩
    have hn := regularNormBaseChangeFixedUnitsVal_norm_of_unitary σ δ R ha z
    have hk'' : k' = k * NR z := by
      rw [hz]
      exact (mul_div_cancel k k').symm
    rw [← hk', hk'', _root_.map_mul, hn, ← hk, ← mul_assoc,
      (regularNormTensorUnitsVal_commute_fixedUnit σ δ R z k).eq]

/-- Extension of scalars commutes with Gram values. -/
theorem leftGram_baseChangeUnit (y : Aˣ) :
    (sR).leftGram (baseChangeUnit R y) = baseChangeUnit R ((s).leftGram y) := by
  apply Units.ext
  simp only [AlgebraInvolution.leftGram, Units.val_mul, units_val, baseChangeUnit_val,
    baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Extension of scalars preserves unitary units. -/
theorem baseChangeUnit_mem_unitary {g : Aˣ} (hg : g ∈ (s).unitary) :
    baseChangeUnit R g ∈ (sR).unitary := by
  rw [(sR).mem_unitary_iff, baseChangeUnit_val, baseChange_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ((s).mem_unitary_iff _).mp hg]
  rfl

end BaseChange

section Adelic

set_option hygiene false in
local notation "𝔸" => NumberField.AdeleRing (𝓞 E) E
set_option hygiene false in
local notation "s𝔸" => (s).baseChange 𝔸
set_option hygiene false in
local notation "β𝔸" => regularNormBaseChangeFixedUnitsVal σ δ 𝔸

private theorem mem_tensorNorm_range_iff (t : (C₀ ⊗[E] 𝔸)ˣ) :
    t ∈ (tensorNormUnits C₀ C (C₀ ⊗[E] 𝔸)).range ↔
      regularNormFixedIdeles σ δ t ∈ (IdeleGroup.norm C₀ C).range := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨regularNormIdeles σ δ z, (regularNormFixedIdeles_norm σ δ z).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨(regularNormIdeles σ δ).symm w, (regularNormFixedIdeles σ δ).injective ?_⟩
    rw [regularNormFixedIdeles_norm, MulEquiv.apply_symm_apply, hw]

/-- **The Gram class of an adelic unitary conjugate.** For an adelic unit `x` with `x⁻¹ a x`
unitary, the class modulo idèle norms from `C` of the idèle of `C₀` given by the Gram value
`x σ(x)`. -/
def unitaryGramClass (ha : a ∈ (s).unitary) (x : (𝔸 ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary) : QuadraticIdeleNormClass C₀ C :=
  QuotientGroup.mk (regularNormFixedIdeles σ δ
    (exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram σ δ 𝔸 ha x hx).choose)

/-- The Gram class is the class of the idèle of any Gram parameter `k` of `x`. -/
theorem unitaryGramClass_eq (ha : a ∈ (s).unitary) (x : (𝔸 ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary) (k : (C₀ ⊗[E] 𝔸)ˣ)
    (hk : β𝔸 k = (s𝔸).leftGram x) :
    unitaryGramClass σ δ ha x hx = QuotientGroup.mk (regularNormFixedIdeles σ δ k) := by
  have h := (exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram σ δ 𝔸 ha x hx).choose_spec
  rw [unitaryGramClass, fixedTensorUnitsVal_injective σ δ 𝔸 (h.trans hk.symm)]

/-- **Gram classes classify adelic unitary conjugacy.** Two adelic unitary conjugates
`x⁻¹ a x` and `x'⁻¹ a x'` of a unitary regular norm are conjugate by an adelic unitary unit
exactly when their Gram classes agree. -/
theorem unitaryGramClass_eq_iff (ha : a ∈ (s).unitary) (x x' : (𝔸 ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary)
    (hx' : x'⁻¹ * baseChangeUnit 𝔸 a * x' ∈ (s𝔸).unitary) :
    unitaryGramClass σ δ ha x hx = unitaryGramClass σ δ ha x' hx' ↔
      IsTwistedConjugate (s𝔸).unitary (MonoidHom.id (𝔸 ⊗[E] A)ˣ)
        (x⁻¹ * baseChangeUnit 𝔸 a * x) (x'⁻¹ * baseChangeUnit 𝔸 a * x') := by
  obtain ⟨k, hk⟩ := exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram σ δ 𝔸 ha x hx
  obtain ⟨k', hk'⟩ := exists_regularNormBaseChangeFixedUnitsVal_eq_leftGram σ δ 𝔸 ha x' hx'
  rw [unitaryGramClass_eq σ δ ha x hx k hk, unitaryGramClass_eq σ δ ha x' hx' k' hk',
    isUnitaryConjugate_baseChange_iff_div_mem_norm σ δ 𝔸 ha x x' k k' hk hk', QuotientGroup.eq,
    mem_tensorNorm_range_iff, map_div, inv_mul_eq_div]

/-- **Gram classes of rational points.** The Gram class of a rational unitary conjugate
`y⁻¹ a y` is the class of the principal idèle of its rational Gram parameter. -/
theorem unitaryGramClass_baseChangeUnit (ha : a ∈ (s).unitary) (y : Aˣ) (l : C₀ˣ)
    (hl : i₀ l = (s).leftGram y)
    (hx : (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary) :
    unitaryGramClass σ δ ha (baseChangeUnit 𝔸 y) hx =
      QuotientGroup.mk (IdeleGroup.principalIdele C₀ l) := by
  rw [unitaryGramClass_eq σ δ ha _ hx
    (Units.map (Algebra.TensorProduct.includeLeft : C₀ →ₐ[E] C₀ ⊗[E] 𝔸).toMonoidHom l),
    regularNormFixedIdeles_principal]
  rw [regularNormBaseChangeFixedUnitsVal_principal, hl, leftGram_baseChangeUnit]

/-- **Rational and adelic unitary conjugacy agree.** Two rational unitary conjugates of a
unitary regular norm are conjugate by a rational unitary unit exactly when their adelic Gram
classes agree; the proof uses the Hasse norm theorem for `C / C₀`. -/
theorem isUnitaryConjugate_iff_unitaryGramClass_eq (ha : a ∈ (s).unitary) (y y' : Aˣ)
    (hy : y⁻¹ * a * y ∈ (s).unitary) (hy' : y'⁻¹ * a * y' ∈ (s).unitary)
    (hx : (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary)
    (hx' : (baseChangeUnit 𝔸 y')⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y' ∈ (s𝔸).unitary) :
    IsTwistedConjugate (s).unitary (MonoidHom.id Aˣ) (y⁻¹ * a * y) (y'⁻¹ * a * y') ↔
      unitaryGramClass σ δ ha (baseChangeUnit 𝔸 y) hx =
        unitaryGramClass σ δ ha (baseChangeUnit 𝔸 y') hx' := by
  obtain ⟨l, hl⟩ := exists_regularNormFixedUnitsVal_eq_leftGram σ δ ha y hy
  obtain ⟨l', hl'⟩ := exists_regularNormFixedUnitsVal_eq_leftGram σ δ ha y' hy'
  rw [isUnitaryConjugate_iff_div_mem_norm σ δ ha y y' l l' hl hl',
    unitaryGramClass_baseChangeUnit σ δ ha y l hl hx,
    unitaryGramClass_baseChangeUnit σ δ ha y' l' hl' hx', QuotientGroup.eq, inv_mul_eq_div,
    ← _root_.map_div, principalIdele_mem_quadraticNorm_range_iff]

/-- **Every adelic Gram class of the ambient class is rational.** If `C₀` has a real place, the
Gram class of every adelic unitary conjugate `x⁻¹ a x` is the Gram class of a rational unitary
conjugate `y⁻¹ a y`. -/
theorem exists_rational_unitaryGramClass_eq (ha : a ∈ (s).unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) (x : (𝔸 ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary) :
    ∃ (y : Aˣ) (_ : y⁻¹ * a * y ∈ (s).unitary)
      (hy𝔸 : (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary),
      unitaryGramClass σ δ ha (baseChangeUnit 𝔸 y) hy𝔸 = unitaryGramClass σ δ ha x hx := by
  obtain ⟨y, hy, hc⟩ := exists_rational_unitaryConjugate_of_regularNorm σ δ ha w hw x hx
  have he : (baseChangeUnit (k := E) 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y =
      baseChangeUnit 𝔸 (y⁻¹ * a * y) := by
    simp only [_root_.map_mul, _root_.map_inv]
  have hy𝔸 : (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary := by
    rw [he]
    exact baseChangeUnit_mem_unitary σ 𝔸 hy
  refine ⟨y, hy, hy𝔸, (unitaryGramClass_eq_iff σ δ ha _ x hy𝔸 hx).mpr ?_⟩
  rw [he]
  exact hc

end Adelic

end Langlands.Shimura.HarrisClozel

import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramClasses
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum

/-! # Regrouping the rational unitary classes of an ambient class by Gram classes

For a regular unitary twisted norm `a`, the rational unitary conjugates `g = y⁻¹ a y` by ambient
units are classified up to rational unitary conjugacy by their adelic Gram classes, and every
adelic Gram class of the ambient class occurs when the fixed field `C₀` has a real place. For a
family of pairwise non-conjugate rational unitary elements that represents exactly the rational
classes satisfying a conjugation-invariant adelic condition, the members in the ambient class of
`a` correspond bijectively to the adelic Gram classes satisfying that condition. -/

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
local notation "𝔸" => NumberField.AdeleRing (𝓞 E) E
set_option hygiene false in
local notation "s𝔸" => (s).baseChange 𝔸

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

omit hreg in
/-- `g` is a unitary unit of the form `y⁻¹ a y` for a unit `y` of `A`: a rational unitary
element in the ambient conjugacy class of `a`. -/
def IsAmbientUnitaryConjugate (g : Aˣ) : Prop :=
  g ∈ (s).unitary ∧ ∃ y : Aˣ, y⁻¹ * a * y = g

private theorem baseChange_conj_eq (y : Aˣ) :
    (baseChangeUnit (k := E) 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y =
      baseChangeUnit 𝔸 (y⁻¹ * a * y) := by
  simp only [_root_.map_mul, _root_.map_inv]

private theorem baseChange_conj_mem_unitary {y : Aˣ} (hy : y⁻¹ * a * y ∈ (s).unitary) :
    (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary := by
  rw [baseChange_conj_eq]
  exact baseChangeUnit_mem_unitary σ 𝔸 hy

/-- The adelic Gram class of a rational unitary conjugate `g` of a unitary `a`, computed from a
chosen unit `y` with `y⁻¹ a y = g`. -/
def rationalGramClass (ha : a ∈ (s).unitary) (g : Aˣ) (hg : IsAmbientUnitaryConjugate σ δ g) :
    QuadraticIdeleNormClass C₀ C :=
  unitaryGramClass σ δ ha (baseChangeUnit 𝔸 hg.2.choose)
    (baseChange_conj_mem_unitary σ δ (by rw [hg.2.choose_spec]; exact hg.1))

/-- The rational Gram class does not depend on the conjugating unit. -/
theorem rationalGramClass_eq (ha : a ∈ (s).unitary) (g : Aˣ)
    (hg : IsAmbientUnitaryConjugate σ δ g) (y : Aˣ) (hy : y⁻¹ * a * y = g)
    (hx : (baseChangeUnit 𝔸 y)⁻¹ * baseChangeUnit 𝔸 a * baseChangeUnit 𝔸 y ∈ (s𝔸).unitary) :
    rationalGramClass σ δ ha g hg = unitaryGramClass σ δ ha (baseChangeUnit 𝔸 y) hx := by
  unfold rationalGramClass
  apply (unitaryGramClass_eq_iff σ δ ha _ _ _ hx).mpr
  rw [baseChange_conj_eq, baseChange_conj_eq, hg.2.choose_spec, hy]
  exact IsTwistedConjugate.refl _ _ _

/-- **Rational unitary classes in an ambient class.** Two rational unitary conjugates of `a` are
conjugate by a unitary unit of `A` exactly when their adelic Gram classes agree. -/
theorem rationalGramClass_eq_iff (ha : a ∈ (s).unitary) {g g' : Aˣ}
    (hg : IsAmbientUnitaryConjugate σ δ g) (hg' : IsAmbientUnitaryConjugate σ δ g') :
    rationalGramClass σ δ ha g hg = rationalGramClass σ δ ha g' hg' ↔
      IsTwistedConjugate (s).unitary (MonoidHom.id Aˣ) g g' := by
  obtain ⟨y, hy⟩ := hg.2
  obtain ⟨y', hy'⟩ := hg'.2
  have h1 : y⁻¹ * a * y ∈ (s).unitary := by rw [hy]; exact hg.1
  have h2 : y'⁻¹ * a * y' ∈ (s).unitary := by rw [hy']; exact hg'.1
  rw [rationalGramClass_eq σ δ ha g hg y hy (baseChange_conj_mem_unitary σ δ h1),
    rationalGramClass_eq σ δ ha g' hg' y' hy' (baseChange_conj_mem_unitary σ δ h2),
    ← isUnitaryConjugate_iff_unitaryGramClass_eq σ δ ha y y' h1 h2, hy, hy']

/-- **Every adelic Gram class is rational.** If `C₀` has a real place, every adelic Gram class
of the ambient class of `a` is the Gram class of a rational unitary conjugate of `a`. -/
theorem exists_rationalGramClass_eq (ha : a ∈ (s).unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) (x : (𝔸 ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary) :
    ∃ (g : Aˣ) (hg : IsAmbientUnitaryConjugate σ δ g),
      rationalGramClass σ δ ha g hg = unitaryGramClass σ δ ha x hx := by
  obtain ⟨y, hy, hy𝔸, h⟩ := exists_rational_unitaryGramClass_eq σ δ ha w hw x hx
  exact ⟨y⁻¹ * a * y, ⟨hy, y, rfl⟩, (rationalGramClass_eq σ δ ha _ _ y rfl hy𝔸).trans h⟩

section Family

variable (ha : a ∈ (s).unitary) {m : ℕ} (g : Fin m → Aˣ)

/-- **Distinct representatives have distinct Gram classes.** For pairwise non-conjugate
rational unitary elements, the members in the ambient class of `a` have pairwise distinct
adelic Gram classes. -/
theorem injective_rationalGramClass
    (hdistinct : ∀ i j, IsTwistedConjugate (s).unitary (MonoidHom.id Aˣ) (g i) (g j) → i = j) :
    Function.Injective (fun j : {j : Fin m // IsAmbientUnitaryConjugate σ δ (g j)} =>
      rationalGramClass σ δ ha (g j) j.2) := by
  intro i j h
  exact Subtype.ext (hdistinct _ _ ((rationalGramClass_eq_iff σ δ ha i.2 j.2).mp h))

/-- **Regrouping by Gram classes.** Let `g` be a family of rational unitary elements and `P` a
condition on adelic units that is invariant under adelic unitary conjugation. Assume that every `g j` satisfies `P` after extension of
scalars, and that every rational unitary element satisfying `P` is unitary-conjugate to some
`g j`. If `C₀` has a real place, the Gram classes of the members in the ambient class of `a` are
exactly the adelic Gram classes of the adelic unitary conjugates `x⁻¹ a x` satisfying `P`. -/
theorem range_rationalGramClass (w : NumberField.InfinitePlace C₀) (hw : w.IsReal)
    (P : (𝔸 ⊗[E] A)ˣ → Prop)
    (hP : ∀ u v, IsTwistedConjugate (s𝔸).unitary (MonoidHom.id (𝔸 ⊗[E] A)ˣ) u v → P u → P v)
    (hcontrib : ∀ j, P (baseChangeUnit 𝔸 (g j)))
    (hcover : ∀ g' : Aˣ, g' ∈ (s).unitary → P (baseChangeUnit 𝔸 g') →
      ∃ j, IsTwistedConjugate (s).unitary (MonoidHom.id Aˣ) (g j) g') :
    Set.range (fun j : {j : Fin m // IsAmbientUnitaryConjugate σ δ (g j)} =>
        rationalGramClass σ δ ha (g j) j.2) =
      {q | ∃ (x : (𝔸 ⊗[E] A)ˣ) (hx : x⁻¹ * baseChangeUnit 𝔸 a * x ∈ (s𝔸).unitary),
        unitaryGramClass σ δ ha x hx = q ∧ P (x⁻¹ * baseChangeUnit 𝔸 a * x)} := by
  ext q
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := j.2.2
    have h1 : y⁻¹ * a * y ∈ (s).unitary := by rw [hy]; exact j.2.1
    refine ⟨baseChangeUnit 𝔸 y, baseChange_conj_mem_unitary σ δ h1,
      (rationalGramClass_eq σ δ ha _ j.2 y hy _).symm, ?_⟩
    rw [baseChange_conj_eq, hy]
    exact hcontrib j
  · rintro ⟨x, hx, rfl, hPx⟩
    obtain ⟨g', hg', hq⟩ := exists_rationalGramClass_eq σ δ ha w hw x hx
    obtain ⟨y', hy'⟩ := hg'.2
    have h1 : y'⁻¹ * a * y' ∈ (s).unitary := by rw [hy']; exact hg'.1
    have hconj := (unitaryGramClass_eq_iff σ δ ha _ x (baseChange_conj_mem_unitary σ δ h1) hx).mp
      ((rationalGramClass_eq σ δ ha g' hg' y' hy' _).symm.trans hq)
    rw [baseChange_conj_eq, hy'] at hconj
    obtain ⟨j, hj⟩ := hcover g' hg'.1 (hP _ _ hconj.symm hPx)
    obtain ⟨c, hc, hcj⟩ := hj.symm
    have hgj : IsAmbientUnitaryConjugate σ δ (g j) := by
      refine ⟨by rw [← hcj]; exact (s).unitary.mul_mem ((s).unitary.mul_mem ((s).unitary.inv_mem hc) hg'.1) hc,
        y' * c, ?_⟩
      rw [← hcj, ← hy']
      simp only [mul_inv_rev, MonoidHom.id_apply, mul_assoc]
    refine ⟨⟨j, hgj⟩, ?_⟩
    exact ((rationalGramClass_eq_iff σ δ ha hgj hg').mpr hj).trans hq

end Family

end Langlands.Shimura.HarrisClozel

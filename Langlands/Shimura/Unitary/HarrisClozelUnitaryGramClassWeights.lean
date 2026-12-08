import Langlands.Shimura.Unitary.HarrisClozelUnitaryAdelicOrbitalIntegrals
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramClasses

/-! # Gram-class weights of the unitary orbital integrals

Let `p` be a principal point of the rational unitary group `G₀` of a division datum whose
coordinates are a regular twisted norm `a`, and `μC` a right-invariant measure on its centralizer
in the norm-one adelic points `N₀`, finite on compacts and positive on nonempty open sets. Let
`x'` be an adelic point whose coordinates are `x⁻¹ (1 ⊗ a) x` and which admits a quotient measure
compatible with Haar measure and the image of `μC`. Then the orbital integral at `x'` with such a
quotient measure does not depend on the choices, and it takes the same value at every conjugate
of `x'` under `N₀`. Since adelic Gram classes classify these points up to conjugation by `N₀`,
the weight of the Gram class of `x` is the orbital integral at `x'`. The module also shows, for a
locally compact second countable subgroup with its Borel structure and a fixed ambient measure,
that a compatible quotient measure for one right Haar measure on the subgroup gives one for every
right Haar measure on it. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Algebra Langlands.ClassFieldTheory.Global
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.HarrisClozel

section Scaling

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
  [MeasurableSpace (LeftQuotient H)]

private theorem quotientAverage_smul (μH : Measure H) [μH.IsMulRightInvariant] (c : ℝ≥0)
    (f : G → ℂ) (q : LeftQuotient H) :
    quotientAverage H (c • μH) f q = (c : ℝ) • quotientAverage H μH f q := by
  induction q using Quotient.inductionOn with
  | h g => rw [quotientAverage_mk, quotientAverage_mk, integral_smul_nnreal_measure,
      NNReal.smul_def]

/-- Scaling the subgroup measure by `c ≠ 0` and the quotient measure by `c⁻¹` keeps
compatibility. -/
theorem isCompatible_smul_subgroup {μG : Measure G} {μH : Measure H} [μH.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} (h : IsCompatible H μG μH ν) {c : ℝ≥0} (hc : c ≠ 0) :
    IsCompatible H μG (c • μH) (c⁻¹ • ν) where
  nonzero := by
    rw [Ne, smul_eq_zero, not_or]
    exact ⟨by exact_mod_cast inv_ne_zero hc, h.nonzero⟩
  regular := by
    have := h.regular
    infer_instance
  right_invariant g := (h.right_invariant g).smul_measure c⁻¹
  averaging_integrable f hf hfc := by
    have hq : quotientAverage H (c • μH) f = (c : ℝ) • quotientAverage H μH f :=
      funext (quotientAverage_smul μH c f)
    rw [hq]
    exact ((h.averaging_integrable f hf hfc).smul (c : ℝ)).smul_measure_nnreal
  integral_formula f hf hfc := by
    have hq : quotientAverage H (c • μH) f = (c : ℝ) • quotientAverage H μH f :=
      funext (quotientAverage_smul μH c f)
    rw [hq, integral_smul_nnreal_measure, NNReal.smul_def]
    simp only [Pi.smul_apply]
    rw [integral_smul, h.integral_formula f hf hfc, smul_smul, NNReal.coe_inv,
      inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_smul]

/-- On a locally compact second countable subgroup with its Borel structure, if some quotient
measure is
compatible with `μG` and a right-invariant measure `μH`, then for every other right-invariant
measure `μH'` (both finite on compacts and positive on nonempty open sets) some quotient measure is
compatible with `μG` and `μH'`. -/
theorem exists_isCompatible_of_isMulRightInvariant [BorelSpace H] [LocallyCompactSpace H]
    [SecondCountableTopology H] {μG : Measure G} {μH μH' : Measure H} [μH.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure] [μH'.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μH'] [μH'.IsOpenPosMeasure] {ν : Measure (LeftQuotient H)}
    (h : IsCompatible H μG μH ν) : ∃ ν' : Measure (LeftQuotient H), IsCompatible H μG μH' ν' := by
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_isMulRightInvariant μH μH'
  subst he
  exact ⟨c⁻¹ • ν, isCompatible_smul_subgroup h hc⟩

end Scaling

section Adelic

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)
  (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "ι₀" => unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀
local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-- The coordinates `a` of a principal point are unitary. -/
theorem twistedNorm_mem_unitary_of_rational {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    D.involution.twistedNorm δ ∈ D.involution.unitary :=
  hp ▸ (rationalNormOneEquiv D p).2

/-- The coordinates `x⁻¹ (1 ⊗ a) x` of a norm-one adelic point are unitary. -/
theorem conj_mem_unitary_of_unitaryNormOneEquiv (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) : x⁻¹ * aE * x ∈ U𝔸 :=
  hx' ▸ (ι₀ x').2

open Classical in
/-- **The orbital integral at an adelic conjugate.** For `x' ∈ N₀`, the orbital integral of `φ`
at `x'` with a chosen quotient measure compatible with Haar measure on `N₀` and the image
`unitaryAdelicCentralizerMeasure` of `μC` for a chosen unit `x` with coordinates
`ι₀ x' = x⁻¹ (1 ⊗ a) x`; zero if no such `x` and quotient measure exist. -/
def unitaryAdelicOrbitalIntegral {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (φ : N₀ → ℂ) (x' : N₀) : ℂ :=
  if h : ∃ (x : (Adeles E ⊗[E] A)ˣ) (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))),
      IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
        (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) ν then
    twistedOrbitalIntegral (MonoidHom.id N₀) x' h.choose_spec.choose_spec.choose φ
  else 0

/-- `unitaryAdelicOrbitalIntegral` is the orbital integral for any admissible choice of the unit
and of the compatible quotient measure. -/
theorem unitaryAdelicOrbitalIntegral_eq {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure] (φ : N₀ → ℂ)
    (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    [m : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) ν) :
    unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ x' =
      twistedOrbitalIntegral (MonoidHom.id N₀) x' ν φ := by
  have e : m = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  subst e
  rw [unitaryAdelicOrbitalIntegral]
  split_ifs with h
  · exact (twistedOrbitalIntegral_unitaryAdelicCentralizerMeasure_eq D hG₀ δ x h.choose hp hx'
      h.choose_spec.choose 1 (twistedConj_one _ _) μC ν hν _
      h.choose_spec.choose_spec.choose_spec φ).2
  · exact absurd ⟨x, hx', ν, hν⟩ h

/-- **Invariance under conjugation.** If `x'` is an adelic conjugate of `p` with a compatible
quotient measure, then `unitaryAdelicOrbitalIntegral` takes the same value at `g⁻¹ x' g` for
every `g ∈ N₀`. -/
theorem unitaryAdelicOrbitalIntegral_twistedConj {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure] (φ : N₀ → ℂ)
    (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    [m : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) ν) (g : N₀) :
    unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ (twistedConj (MonoidHom.id N₀) g x') =
      unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ x' := by
  have e : m = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  subst e
  have hν'' := Langlands.BaseChange.isCompatible_map_twistedConj (MonoidHom.id N₀) x' g _ _
    (Measure.haar : Measure N₀) (unitaryAdelicCentralizerMeasure_mul D hG₀ δ x hp hx' g μC) ν hν
  rw [unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp μC φ _
      (unitaryNormOneEquiv_twistedConj D hG₀ δ x hx' g) _ hν'',
    unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp μC φ x hx' ν hν]
  exact (Langlands.BaseChange.twistedOrbitalIntegral_map_conj (MonoidHom.id N₀) x' g ν φ).2

set_option hygiene false in
local notation "σ" => D.toSecondKindInvolution
set_option hygiene false in
local notation "C" => D.involution.normCentralizer δ
set_option hygiene false in
local notation "C₀" => regularNormFixedField D.toSecondKindInvolution δ

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension C₀ C := regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional C₀ C :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField C := NumberField.of_module_finite E _
private local instance : NumberField C₀ := NumberField.of_module_finite E _

open Classical in
/-- **The weight of a Gram class.** For a quadratic idèle norm class `q` of `C / C₀`, the value
of `unitaryAdelicOrbitalIntegral` at a chosen point `x' ∈ N₀` whose coordinates are
`x⁻¹ (1 ⊗ a) x` for a unit `x` of Gram class `q`; zero if no such point exists. -/
def unitaryGramClassWeight {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (φ : N₀ → ℂ) (q : QuadraticIdeleNormClass C₀ C) : ℂ :=
  if h : ∃ (x' : N₀) (x : (Adeles E ⊗[E] A)ˣ)
      (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x),
      unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) x
        (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx') = q then
    unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ h.choose
  else 0

/-- **The orbital integral is a function of the Gram class.** If `x' ∈ N₀` has coordinates
`x⁻¹ (1 ⊗ a) x` and admits a quotient measure compatible with Haar measure and the image of
`μC`, then the weight of the Gram class of `x` is the orbital integral at `x'`. -/
theorem unitaryGramClassWeight_class {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure] (φ : N₀ → ℂ)
    (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    [m : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x'))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) ν) :
    unitaryGramClassWeight D hG₀ δ hp μC φ
        (unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) x
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx')) =
      unitaryAdelicOrbitalIntegral D hG₀ δ hp μC φ x' := by
  have e : m = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  subst e
  have h : ∃ (x'' : N₀) (x₂ : (Adeles E ⊗[E] A)ˣ)
      (hx₂ : ((ι₀ x'' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₂⁻¹ * aE * x₂),
      unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) x₂
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x₂ hx₂) =
        unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) x
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ x hx') := ⟨x', x, hx', rfl⟩
  rw [unitaryGramClassWeight, dite_eq_left h]
  obtain ⟨x₂, hx₂, hq⟩ := h.choose_spec
  obtain ⟨u, hu, hconj⟩ := (unitaryGramClass_eq_iff σ δ _ x₂ x _ _).mp hq
  have hg : twistedConj (MonoidHom.id N₀) ((ι₀).symm ⟨u, hu⟩) h.choose = x' := by
    apply (ι₀).injective
    apply Subtype.ext
    rw [twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
      MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hx₂, hx']
    exact hconj
  have hback : h.choose = twistedConj (MonoidHom.id N₀) ((ι₀).symm ⟨u, hu⟩)⁻¹ x' := by
    have h2 := congrArg (twistedConj (MonoidHom.id N₀) ((ι₀).symm ⟨u, hu⟩)⁻¹) hg
    rw [twistedConj_mul, mul_inv_cancel, twistedConj_one] at h2
    exact h2
  rw [hback]
  exact unitaryAdelicOrbitalIntegral_twistedConj D hG₀ δ hp μC φ x hx' ν hν _

end Adelic

end Langlands.Shimura.HarrisClozel

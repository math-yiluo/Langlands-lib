import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramClassWeights
import Langlands.Shimura.Unitary.HarrisClozelUnitaryCentralizerVolumes
import Langlands.Shimura.Unitary.HarrisClozelUnitaryTraceGramClasses

/-! # Orbital terms of the principal unitary classes and Gram-class weights

Let `p` be a principal point of the rational unitary group `G₀` of a division datum whose
coordinates are a regular twisted norm `a`, with a measure `μC` on its centralizer in the norm-one
adelic points `N₀` and a compatible volume `νΓ`. At a principal point `p'` with coordinates
`y⁻¹ a y`, the orbital term of the unitary trace formula is the volume of `νΓ` times the weight of
the Gram class of `1 ⊗ y`. Summing over the representatives of the contributing classes whose
coordinates lie in the ambient class of `a`, the orbital terms add up to the volume of `νΓ` times
the sum of the weights over the Gram classes of the contributing adelic unitary conjugates of
`1 ⊗ a`. -/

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

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-- **The orbital term at a principal conjugate.** Let `p, p' ∈ Γ₀` have coordinates `a` and
`y⁻¹ a y` with `y ∈ Aˣ`, let `μC` be a right-invariant measure on the centralizer of `p`, finite on
compacts and positive on open sets, and `νΓ` compatible with `μC` and counting measure. For every
admissible triple `(μ'', ν'', νΓ'')` at `p'`, the orbital term at `p'` is the volume of `νΓ` times
the weight of the Gram class of `1 ⊗ y`. -/
theorem twistedOrbitalTerm_eq_unitaryGramClassWeight (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    [m : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (νΓ : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p))))
    (hνΓ : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)) μC
      Measure.count νΓ)
    (μ'' : Measure (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))) [μ''.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ''] [μ''.IsOpenPosMeasure]
    (ν'' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))))
    (νΓ'' : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p'))))
    (hν'' : IsCompatible (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))
      (Measure.haar : Measure N₀) μ'' ν'')
    (hνΓ'' : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p')) μ''
      Measure.count νΓ'') (φ : N₀ → ℂ) :
    twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) (p' : N₀) ν'' νΓ'' φ =
      ((νΓ Set.univ).toReal : ℂ) * unitaryGramClassWeight D hG₀ δ hp μC φ
        (unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp)
          (baseChangeUnit (Adeles E) y)
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ _
            (unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp'))) := by
  have e : m = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  subst e
  have hx' := unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp'
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)) :=
    (isClosed_twistedCentralizer (MonoidHom.id N₀) continuous_id
      (p' : N₀)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨νC', hνC'⟩ : ∃ νC' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (p' : N₀))),
      IsCompatible (twistedCentralizer (MonoidHom.id N₀) (p' : N₀)) (Measure.haar : Measure N₀)
        (unitaryAdelicCentralizerMeasure D hG₀ δ (baseChangeUnit (Adeles E) y) hp hx' μC) νC' :=
    exists_isCompatible_of_isMulRightInvariant hν''
  rw [(twistedOrbitalTerm_eq_of_unitaryCentralizerConj D hG₀ δ y hp hp' μC νΓ hνΓ _
      (unitaryAdelicCentralizerMeasure_rational D hG₀ δ y hp hp' μC) νC' hνC' μ'' ν'' νΓ''
      hν'' hνΓ'').2.2 φ,
    unitaryGramClassWeight_class D hG₀ δ hp μC φ _ hx' νC' hνC',
    unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp μC φ _ hx' νC' hνC']

/-- **Contributing Gram classes.** For a test function `f` on `N₀`, the adelic Gram classes of
the units `x` of `𝔸_E ⊗_E A` for which `x⁻¹ (1 ⊗ a) x` is unitary and contributing for `f`. -/
def contributingGramClasses (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (f : N₀ → ℂ) : Set (QuadraticIdeleNormClass C₀ C) :=
  {q | ∃ (x : (Adeles E ⊗[E] A)ˣ) (hx : x⁻¹ * aE * x ∈ U𝔸),
    unitaryGramClass σ δ ha x hx = q ∧
      IsUnitaryContributing D (isDivision_of_divisionRing D) hG₀ f (x⁻¹ * aE * x)}

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

/-- If `C₀` has a real place, the contributing Gram classes are the rational Gram classes of the
representatives of the contributing classes whose coordinates lie in the ambient class of `a`. -/
theorem range_rationalGramClass_eq_contributingGramClasses
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    Set.range (fun j : {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)} =>
      rationalGramClass σ δ ha (contributingUnitaryRepresentative D r j) j.2) =
      contributingGramClasses D hG₀ δ ha f :=
  range_contributingGramClass D r hG₀ δ ha w hw

include r in
/-- If `C₀` has a real place and `f` has a family `r` of representatives of its contributing
classes, there are finitely many contributing Gram classes. -/
theorem finite_contributingGramClasses (ha : D.involution.twistedNorm δ ∈ D.involution.unitary)
    (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    (contributingGramClasses D hG₀ δ ha f).Finite := by
  rw [← range_rationalGramClass_eq_contributingGramClasses D hG₀ δ r ha w hw]
  exact Set.finite_range _

/-- **The orbital term at a representative in the ambient class.** If the coordinates of the
representative `r.representative j` of a contributing class are a unitary conjugate `y⁻¹ a y` of
`a` with `y ∈ Aˣ`, then for every admissible triple at it the orbital term is the volume of `νΓ`
times the weight of the rational Gram class of the representative. -/
theorem twistedOrbitalTerm_contributingRepresentative_eq {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (j : Fin r.count)
    (hj : IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j))
    [MeasurableSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [BorelSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (νΓ : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p))))
    (hνΓ : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)) μC
      Measure.count νΓ)
    (μ'' : Measure (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))
    [μ''.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ''] [μ''.IsOpenPosMeasure]
    (ν'' : Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))))
    (νΓ'' : Measure (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j)))))
    (hν'' : IsCompatible (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))
      (Measure.haar : Measure N₀) μ'' ν'')
    (hνΓ'' : IsCompatible ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))) μ'' Measure.count νΓ'')
    (φ : N₀ → ℂ) :
    twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) (r.representative j : N₀) ν'' νΓ'' φ =
      ((νΓ Set.univ).toReal : ℂ) * unitaryGramClassWeight D hG₀ δ hp μC φ
        (rationalGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp)
          (contributingUnitaryRepresentative D r j) hj) := by
  obtain ⟨y, hy⟩ := hj.2
  have hp' : ((rationalNormOneEquiv D (r.representative j) : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y := hy.symm
  rw [twistedOrbitalTerm_eq_unitaryGramClassWeight D hG₀ δ y hp hp' μC νΓ hνΓ μ'' ν'' νΓ''
      hν'' hνΓ'' φ, rationalGramClass_eq σ δ _ _ hj y hy]

open Classical in
/-- **Summing the weights over the representatives.** If `C₀` has a real place, the sum of the
weights of the rational Gram classes of the representatives in the ambient class of `a` is the
sum of the weights over the Gram classes of the contributing adelic unitary conjugates of
`1 ⊗ a`. -/
theorem sum_unitaryGramClassWeight_contributingRepresentative {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    (φ : N₀ → ℂ) (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    ∑ j : {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)},
      unitaryGramClassWeight D hG₀ δ hp μC φ
        (rationalGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp)
          (contributingUnitaryRepresentative D r j) j.2) =
      ∑ᶠ q ∈ contributingGramClasses D hG₀ δ (twistedNorm_mem_unitary_of_rational D δ hp) f,
        unitaryGramClassWeight D hG₀ δ hp μC φ q := by
  rw [← range_rationalGramClass_eq_contributingGramClasses D hG₀ δ r
      (twistedNorm_mem_unitary_of_rational D δ hp) w hw,
    finsum_mem_range (injective_contributingGramClass D r δ _), finsum_eq_sum_of_fintype]

open Classical in
/-- **The orbital terms of an ambient class.** If `C₀` has a real place and every representative
in the ambient class of `a` carries an admissible triple, the sum of their orbital terms is the
volume of `νΓ` times the sum of the weights over the contributing Gram classes. -/
theorem sum_twistedOrbitalTerm_contributingRepresentative_eq {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    [∀ j, MeasurableSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [∀ j, BorelSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)))]
    [∀ j, MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
    [∀ j, BorelSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (νΓ : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p))))
    (hνΓ : IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) p)) μC
      Measure.count νΓ)
    (μ'' : ∀ j, Measure (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))
    [∀ j, (μ'' j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μ'' j)]
    [∀ j, (μ'' j).IsOpenPosMeasure]
    (ν'' : ∀ j, Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))))
    (νΓ'' : ∀ j, Measure (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j)))))
    (hν'' : ∀ j, IsCompatible (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀))
      (Measure.haar : Measure N₀) (μ'' j) (ν'' j))
    (hνΓ'' : ∀ j, IsCompatible ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))) (μ'' j) Measure.count (νΓ'' j))
    (φ : N₀ → ℂ) (w : NumberField.InfinitePlace C₀) (hw : w.IsReal) :
    ∑ j : {j : Fin r.count //
        IsAmbientUnitaryConjugate σ δ (contributingUnitaryRepresentative D r j)},
      twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) (r.representative j : N₀) (ν'' j) (νΓ'' j) φ =
      ((νΓ Set.univ).toReal : ℂ) *
        ∑ᶠ q ∈ contributingGramClasses D hG₀ δ (twistedNorm_mem_unitary_of_rational D δ hp) f,
          unitaryGramClassWeight D hG₀ δ hp μC φ q := by
  rw [← sum_unitaryGramClassWeight_contributingRepresentative D hG₀ δ r hp μC φ w hw,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    twistedOrbitalTerm_contributingRepresentative_eq D hG₀ δ r hp j.1 j.2 μC νΓ hνΓ (μ'' j.1)
      (ν'' j.1) (νΓ'' j.1) (hν'' j.1) (hνΓ'' j.1) φ

end Adelic

end Langlands.Shimura.HarrisClozel

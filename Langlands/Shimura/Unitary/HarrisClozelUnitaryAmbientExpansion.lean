import Langlands.Shimura.Unitary.HarrisClozelUnitaryRationalGramWeights
import Langlands.Shimura.Unitary.HarrisClozelFibreTraceExpansion

/-! # The orbital terms of the unitary trace formula by ambient classes

Let `r` be a family of representatives of the contributing conjugacy classes of principal points
of the rational unitary group `G₀` of a division datum, and suppose that the coordinates of each
representative are a regular twisted norm. Group the representatives by the conjugacy classes of
their coordinates under `Aˣ`, the ambient classes. If every fixed field of the centralizer of a
coordinate has a real place and every representative carries an admissible triple of measures,
the sum of the orbital terms over all representatives is the sum, over the ambient classes, of
the volume at the least index `k` of the class times the sum of the Gram-class weights over the
contributing Gram classes of that ambient class. The weights and volumes are not compared with
the division algebra side here. -/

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

section Ambient

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

private local instance instFieldNormCentralizer (δ : Aˣ)
    [h : Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Field (D.involution.normCentralizer δ) :=
  regularNormCentralizerField D.toSecondKindInvolution δ h.out
private local instance instFiniteDimensionalNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance instIsQuadraticExtensionNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    Algebra.IsQuadraticExtension (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  regularNorm_isQuadraticExtension D.toSecondKindInvolution δ
private local instance instFiniteDimensionalFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional (regularNormFixedField D.toSecondKindInvolution δ)
      (D.involution.normCentralizer δ) :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance instNumberFieldNormCentralizer (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (D.involution.normCentralizer δ) :=
  NumberField.of_module_finite E _
private local instance instNumberFieldFixedField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

open Classical in
/-- The indices of the representatives whose coordinates lie in the ambient class of the twisted
norm of `δ`. -/
def ambientRepresentativeIndices (δ : Aˣ) : Finset (Fin r.count) :=
  Finset.univ.filter fun j =>
    IsAmbientUnitaryConjugate D.toSecondKindInvolution δ (contributingUnitaryRepresentative D r j)

theorem mem_ambientRepresentativeIndices_iff (δ : Aˣ) (j : Fin r.count) :
    j ∈ ambientRepresentativeIndices D r δ ↔
      IsAmbientUnitaryConjugate D.toSecondKindInvolution δ
        (contributingUnitaryRepresentative D r j) := by
  classical
  simp only [ambientRepresentativeIndices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If the coordinates of the representatives are the twisted norms of `δ j`, the ambient
classes of the `δ k` partition the representatives: each `k` lies in its own class, and the class
of any member of the class of `k` is the class of `k`. -/
theorem ambientRepresentativeIndices_partition (δ : Fin r.count → Aˣ)
    (hδ : ∀ k, contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δ k)) :
    (∀ k, k ∈ ambientRepresentativeIndices D r (δ k)) ∧
      ∀ j k, j ∈ ambientRepresentativeIndices D r (δ k) →
        ambientRepresentativeIndices D r (δ j) = ambientRepresentativeIndices D r (δ k) := by
  refine ⟨fun k => ?_, fun j k hj => ?_⟩
  · rw [mem_ambientRepresentativeIndices_iff]
    refine ⟨contributingUnitaryRepresentative_mem_unitary D r k, 1, ?_⟩
    rw [inv_one, one_mul, mul_one, hδ k]
  · rw [mem_ambientRepresentativeIndices_iff] at hj
    obtain ⟨-, y, hy⟩ := hj
    rw [hδ j] at hy
    ext i
    rw [mem_ambientRepresentativeIndices_iff, mem_ambientRepresentativeIndices_iff]
    constructor
    · rintro ⟨hu, z, hz⟩
      refine ⟨hu, y * z, ?_⟩
      rw [← hz, ← hy]
      group
    · rintro ⟨hu, z, hz⟩
      refine ⟨hu, y⁻¹ * z, ?_⟩
      rw [← hz, ← hy]
      group

open Classical in
/-- **The orbital terms by ambient classes.** Suppose that the coordinates of each
representative `k` are the regular twisted norm of `δ k`, that every fixed field of the
centralizer of a coordinate has a real place, and that every representative carries an
admissible triple. Then the sum of the orbital terms over all representatives is, over the least
indices `k` of the ambient classes, the volume of `νΓ'' k` times the sum of the Gram-class weights
over the contributing Gram classes of the ambient class of `δ k`. -/
theorem sum_twistedOrbitalTerm_eq_sum_leastIndices (δ : Fin r.count → Aˣ)
    (hδ : ∀ k, ((rationalNormOneEquiv D (r.representative k) : D.involution.unitary) : Aˣ) =
      D.involution.twistedNorm (δ k))
    [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
    (hw : ∀ k, ∃ w : NumberField.InfinitePlace
      (regularNormFixedField D.toSecondKindInvolution (δ k)), w.IsReal)
    [∀ j, MeasurableSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [∀ j, BorelSpace (LeftQuotient
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j : N₀)))]
    [∀ j, MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
    [∀ j, BorelSpace (LeftQuotient ((Γ₀).subgroupOf
      (twistedCentralizer (MonoidHom.id N₀) (r.representative j))))]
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
    (φ : N₀ → ℂ) :
    ∑ j, twistedOrbitalTerm Γ₀ (MonoidHom.id N₀) (r.representative j : N₀) (ν'' j) (νΓ'' j) φ =
      ∑ k ∈ Finset.univ.filter (fun k => k ∈ ambientRepresentativeIndices D r (δ k) ∧
          ∀ j ∈ ambientRepresentativeIndices D r (δ k), k ≤ j),
        ((νΓ'' k Set.univ).toReal : ℂ) *
          ∑ᶠ q ∈ contributingGramClasses D hG₀ (δ k)
              (twistedNorm_mem_unitary_of_rational D (δ k) (hδ k)) f,
            unitaryGramClassWeight D hG₀ (δ k) (hδ k) (μ'' k) φ q := by
  obtain ⟨hmem, hconst⟩ := ambientRepresentativeIndices_partition D r δ hδ
  rw [sum_eq_sum_leastIndices (fun k => ambientRepresentativeIndices D r (δ k)) hmem hconst]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨w, hw⟩ := hw k
  rw [Finset.sum_subtype _ (mem_ambientRepresentativeIndices_iff D r (δ k))]
  exact sum_twistedOrbitalTerm_contributingRepresentative_eq D hG₀ (δ k) r (hδ k) (μ'' k)
    (νΓ'' k) (hνΓ'' k) μ'' ν'' νΓ'' hν'' hνΓ'' φ w hw

end Ambient

end Langlands.Shimura.HarrisClozel

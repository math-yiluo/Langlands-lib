import Langlands.Analysis.Local.QuotientWeilKernel
import Langlands.Shimura.PEL.HarrisRegularEllipticSliceCentralizer

/-! # Conjugacy averages at regular elliptic Harris points -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The pushforward to the centralizer quotient weights the compatible quotient
measure by the mass of each coset under the Weil kernel. -/
theorem map_harrisOrbitalQuotient [Module.Finite ℚ A]
    {μ : Measure G₁} [IsHaarMeasure μ] {γ : G} {c : ℝ} (O : OrbitalMeasures D C μ γ c) :
    Measure.map (leftQuotientMap (sliceCentralizer D γ)) μ =
      O.centralizer Set.univ • O.quotient := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let := O.haar
  let := O.rightInvariant
  let H := sliceCentralizer D γ
  have hH : IsClosed (H : Set G₁) := isClosed_sliceCentralizer D γ
  let : LocallyCompactSpace (sliceCentralizer D γ) := hH.locallyCompactSpace
  let : SecondCountableTopology (sliceCentralizer D γ) :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G₁)
  let : SFinite O.centralizer := inferInstance
  let κ := orbitKernel H hH O.centralizer
  have hκ : κ ∘ₘ O.quotient = μ := orbitKernel_comp H hH O.centralizer μ O.quotient O.compatible
  have hq : Measurable (leftQuotientMap H) :=
    (leftQuotient_isOpenQuotientMap H).continuous.measurable
  ext S hS
  rw [Measure.map_apply hq hS]
  refine (congrArg (fun m : Measure G₁ => m (leftQuotientMap H ⁻¹' S)) hκ.symm).trans ?_
  rw [Measure.bind_apply (hq hS) κ.aemeasurable,
    Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_const hS]
  apply lintegral_congr
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    change κ (leftQuotientMap H g) ((leftQuotientMap H) ⁻¹' S) =
      S.indicator (fun _ => O.centralizer Set.univ) (leftQuotientMap H g)
    rw [show κ (leftQuotientMap H g) = _ from orbitKernel_mk H hH O.centralizer g,
      Measure.map_apply (continuous_subtype_val.mul_const g).measurable (hq hS)]
    have hcoset (a : H) : leftQuotientMap H (a.val * g) = leftQuotientMap H g := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [mul_inv_rev]
    by_cases hg : leftQuotientMap H g ∈ S
    · rw [Set.indicator_of_mem hg]
      congr 1
      ext a
      change leftQuotientMap H (a.val * g) ∈ S ↔ True
      rw [hcoset]
      exact iff_true_intro hg
    · rw [Set.indicator_of_notMem hg]
      have hempty : (fun a : H => a.val * g) ⁻¹' ((leftQuotientMap H) ⁻¹' S) =
          ∅ := by
        ext a
        change leftQuotientMap H (a.val * g) ∈ S ↔ False
        rw [hcoset, iff_false]
        exact hg
      rw [hempty, measure_empty]

/-- At a regular elliptic point, integration over the group and on the centralizer
quotient have the same absolute convergence and differ by the centralizer mass. -/
def HarrisRegularEllipticConjugacyAverageStatement : Prop :=
  let : Module.Finite ℚ A := D.finite_rat
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c) (b : G₁ → ℂ), Continuous b →
    (Integrable (fun x : G₁ => b (x⁻¹ * normalized σ γ * x)) μ ↔
      Integrable (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b) O.quotient) ∧
    (∫ x : G₁, b (x⁻¹ * normalized σ γ * x) ∂μ) =
      (O.centralizer Set.univ).toReal • orbitalIntegral (normalized σ γ) O.quotient b

theorem harrisRegularEllipticConjugacyAverage :
    HarrisRegularEllipticConjugacyAverageStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro μ hμ γ hγ he c O b hb
  let := hμ
  let H := sliceCentralizer D γ
  let B := twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) b
  have hB : Continuous B := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : G₁ => b (x⁻¹ * normalized σ γ * x))
    exact hb.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hq : Measurable (leftQuotientMap H) :=
    (leftQuotient_isOpenQuotientMap H).continuous.measurable
  have hmap := map_harrisOrbitalQuotient D C O
  obtain ⟨hfinite, hpos⟩ :=
    harrisRegularEllipticSliceCentralizerVolume D C γ hγ he O.centralizer O.haar
  have hne : O.centralizer Set.univ ≠ 0 := by
    intro hzero
    simp [hzero] at hpos
  change (Integrable (B ∘ leftQuotientMap H) μ ↔ Integrable B O.quotient) ∧
    (∫ x, B (leftQuotientMap H x) ∂μ) =
      (O.centralizer Set.univ).toReal • ∫ q, B q ∂O.quotient
  constructor
  · rw [← integrable_map_measure hB.stronglyMeasurable.aestronglyMeasurable hq.aemeasurable,
      hmap, integrable_smul_measure hne hfinite.ne]
  · rw [← integral_map_of_stronglyMeasurable hq hB.stronglyMeasurable, hmap,
      integral_smul_measure]

end Langlands.Shimura.KottwitzReal

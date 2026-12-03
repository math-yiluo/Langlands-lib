import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Independence of the ambient Haar normalization in the Harris real tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped BigOperators ENNReal NNReal TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

section NormOne

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The norm-one section is closed for the topology on the actual point group. -/
theorem isClosed_normOne : IsClosed (normOne σ : Set (σ.Points ℝ)) := by
  change IsClosed {g : σ.Points ℝ | (multiplier σ g) ^ 2 = 1}
  exact isClosed_eq ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).pow 2)
    continuous_const

variable [Module.Finite ℚ A]

/-- The norm-one section is locally compact. -/
theorem locallyCompactSpace_normOne : LocallyCompactSpace (normOne σ) := by
  let : LocallyCompactSpace (σ.Points ℝ) := σ.points_locallyCompactSpace ℝ
  exact (isClosed_normOne σ).locallyCompactSpace

/-- The norm-one section is Hausdorff. -/
theorem t2Space_normOne : T2Space (normOne σ) := by
  let : T2Space (σ.Points ℝ) := σ.points_t2Space ℝ
  exact inferInstanceAs (T2Space {g : σ.Points ℝ // g ∈ normOne σ})

/-- The norm-one section is second countable in its real point topology. -/
theorem secondCountableTopology_normOne : SecondCountableTopology (normOne σ) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
  have : SecondCountableTopology (ℝ ⊗[ℚ] A) :=
    (AlgebraInvolution.coordinateEquiv ℝ (Module.finBasis ℚ A)).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology (ℝ ⊗[ℚ] A)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := ℝ ⊗[ℚ] A)).symm.secondCountableTopology
  have : SecondCountableTopology ℝᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := ℝ)).symm.secondCountableTopology
  have : SecondCountableTopology (ℝ ⊗[ℚ] A)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology ℝˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology (σ.Points ℝ) := by
    change SecondCountableTopology
      {g : (ℝ ⊗[ℚ] A)ˣ × ℝˣ // g ∈ (σ.baseChange ℝ).similitudes}
    exact TopologicalSpace.Subtype.secondCountableTopology _
  change SecondCountableTopology {g : σ.Points ℝ // g ∈ normOne σ}
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The norm-one section admits a Haar measure in its inherited Borel structure. -/
theorem exists_isHaarMeasure_normOne : ∃ μ : Measure (normOne σ), IsHaarMeasure μ := by
  let : T2Space (normOne σ) := t2Space_normOne σ
  let : LocallyCompactSpace (normOne σ) := locallyCompactSpace_normOne σ
  exact ⟨haar, inferInstance⟩

end NormOne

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

private def TestFunction.scaleValues {χ : Subgroup.center G →* ℂˣ}
    (f : TestFunction σ χ) (c : ℂ) : TestFunction σ χ where
  toFun := c • f.toFun
  smooth := f.smooth.const_smul c
  compact := f.compact.smul_left (f := fun _ : G₁ => c)
  equivariant r g := by
    change c * f.toFun (scalarPoint σ r.val * g) = _ * (c * f.toFun g)
    rw [f.equivariant, mul_left_comm]

private theorem hasLpCoefficients_smul_measure_iff (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) (p : ℝ≥0∞) {c : ℝ≥0} (hc : c ≠ 0) :
    P.HasLpCoefficients (c • μ) p ↔ P.HasLpCoefficients μ p := by
  constructor
  · intro h x y
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
      ((h x y).smul_measure_nnreal (c := c⁻¹))
  · exact fun h x y => (h x y).smul_measure_nnreal

private theorem hasTrace_scaleValues_smul_measure (P : RealRepresentation.{u,v,w,h} D C)
    {μ : Measure G₁} {f : G → ℂ} {z : ℂ} (h : P.HasTrace μ f z) {c : ℝ≥0} (hc : c ≠ 0) :
    P.HasTrace (c • μ) (fun g => ((c⁻¹ : ℝ≥0) : ℝ) * f g) z := by
  obtain ⟨T, hT, htrace, hx⟩ := h
  refine ⟨T, hT, htrace, ?_⟩
  intro x
  let a : ℂ := ((c⁻¹ : ℝ≥0) : ℝ)
  let integrand : G₁ → P.Space := fun g => f g • P.action g x
  have hpoint : (fun g : G₁ => (a * f g) • P.action g x) = fun g => a • integrand g :=
    funext fun g => mul_smul a (f g) _
  change Integrable (fun g : G₁ => (a * f g) • P.action g x) (c • μ) ∧
    T x = ∫ g : G₁, (a * f g) • P.action g x ∂(c • μ)
  rw [hpoint]
  refine ⟨Integrable.smul a (hx x).1.smul_measure_nnreal, ?_⟩
  rw [integral_smul a integrand, integral_smul_nnreal_measure]
  change T x = a • c • ∫ g : G₁, f g • P.action g x ∂μ
  rw [← (hx x).2]
  rw [NNReal.smul_def, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  change T x = (a * Complex.ofReal (c : ℝ)) • T x
  have ha : a * Complex.ofReal (c : ℝ) = 1 := by
    change ((((c⁻¹ : ℝ≥0) : ℝ) : ℂ) * ((c : ℝ) : ℂ)) = 1
    rw [← Complex.ofReal_mul, ← NNReal.coe_mul, inv_mul_cancel₀ hc]
    rfl
  rw [ha, one_smul]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem isPacketMember_smul_measure_iff (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) {c : ℝ≥0} (hc : c ≠ 0) :
    IsPacketMember D C ρ (c • μ) χ P ↔ IsPacketMember D C ρ μ χ P := by
  simp only [IsPacketMember, RealRepresentation.IsDiscreteSeries,
    hasLpCoefficients_smul_measure_iff D C P μ _ hc]

private theorem hasSignedPseudoCoefficientTraces_smul_measure
    {μ : Measure G₁} {χ : Subgroup.center G →* ℂˣ} (P₀ : RealRepresentation.{u,v,w,h} D C)
    (f : TestFunction σ χ) (hf : HasSignedPseudoCoefficientTraces D C ρ μ P₀ f)
    {c : ℝ≥0} (hc : c ≠ 0) :
    HasSignedPseudoCoefficientTraces D C ρ (c • μ) P₀
      (TestFunction.scaleValues D f ((c⁻¹ : ℝ≥0) : ℝ)) := by
  refine ⟨fun P hP ht => ?_, fun P hP => ?_⟩
  · have htemp : P.IsTempered μ :=
      ⟨ht.1, fun p hp => (hasLpCoefficients_smul_measure_iff D C P μ _ hc).mp (ht.2 p hp)⟩
    exact hasTrace_scaleValues_smul_measure D C P (hf.1 P hP htemp) hc
  · refine ⟨fun h => hasTrace_scaleValues_smul_measure D C P ((hf.2 P hP).1 h) hc, ?_⟩
    intro h
    obtain ⟨z, hz⟩ := (hf.2 P hP).2 h
    exact ⟨z, hasTrace_scaleValues_smul_measure D C P hz hc⟩

variable [Module.Finite ℚ A]

private def StableClassMeasures.scaleAmbient {μ : Measure G₁} {γ : G}
    (M : StableClassMeasures D C μ γ) {c : ℝ≥0} (hc : c ≠ 0) :
    StableClassMeasures D C (c • μ) γ where
  densityScale := M.densityScale
  densityScale_pos := M.densityScale_pos
  size := M.size
  representatives := M.representatives
  semisimple := M.semisimple
  inStableClass := M.inStableClass
  distinct := M.distinct
  exhaustive := M.exhaustive
  orbital i :=
    let m := M.orbital i
    letI := m.rightInvariant
    { centralizer := m.centralizer
      haar := m.haar
      rightInvariant := m.rightInvariant
      normalizedDensity := m.normalizedDensity
      quotient := c • m.quotient
      compatible := DiscreteSeriesSelection.isCompatible_nnreal_smul m.compatible hc }
  compactForm := M.compactForm

private theorem hasStableOrbitalValues_smul_measure
    {μ : Measure G₁} {f : G → ℂ} (hf : HasStableOrbitalValues D C ρ μ f)
    {c : ℝ≥0} (hc : c ≠ 0) :
    HasStableOrbitalValues D C ρ (c • μ) (fun g => ((c⁻¹ : ℝ≥0) : ℝ) * f g) := by
  intro γ hγ M
  let a : ℂ := ((c⁻¹ : ℝ≥0) : ℝ)
  let N := StableClassMeasures.scaleAmbient D C M (inv_ne_zero hc)
  have hf' : HasStableOrbitalValues D C ρ (c⁻¹ • (c • μ)) f := by
    rwa [inv_smul_smul₀ hc μ]
  have hvalues := hf' γ hγ N
  let orbit (i : Fin M.size) := twistedOrbitFunction (MonoidHom.id G₁)
    (normalized σ (M.representatives i)) (orbitalTest D (M.representatives i) f)
  have hpoint (i : Fin M.size) :
      twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
          (orbitalTest D (M.representatives i) (fun g => a * f g)) =
        fun q => a * orbit i q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hintegrable (i : Fin M.size) : Integrable (orbit i) (M.orbital i).quotient := by
    have h : Integrable (orbit i) (c⁻¹ • (M.orbital i).quotient) := hvalues.1 i
    simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul] using h.smul_measure_nnreal (c := c)
  have horbit : stableOrbitalIntegral D C M (fun g => a * f g) =
      stableOrbitalIntegral D C N f := by
    simp only [stableOrbitalIntegral]
    apply Finset.sum_congr rfl
    intro i _
    change centralizerSign D C (M.representatives i) *
        (∫ q, twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
          (orbitalTest D (M.representatives i) (fun g => a * f g)) q ∂(M.orbital i).quotient) =
      centralizerSign D C (M.representatives i) *
        (∫ q, orbit i q ∂(c⁻¹ • (M.orbital i).quotient))
    rw [hpoint, integral_const_mul, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
  refine ⟨fun i => ?_, fun he => horbit.trans (hvalues.2.1 he),
    fun he => horbit.trans (hvalues.2.2 he)⟩
  rw [hpoint]
  exact (hintegrable i).const_mul a

/-- The part of the Harris real test function statement at a fixed Haar measure. -/
def HarrisKottwitzRealTestsAtMeasure (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ) : Prop :=
  (∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) ∧
    ∃ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
      (f : Fin m → TestFunction σ χ),
      0 < m ∧
      (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) ∧
      (∀ i, IsPacketMember D C ρ μ χ (packet i)) ∧
      (∀ P : RealRepresentation.{u,v,w,h} D C,
        IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) ∧
      (∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i) ∧
        HasStableOrbitalValues D C ρ μ (f i).toFun) ∧
      HasStableOrbitalValues D C ρ μ (packetAverage D f) ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
        (∀ i : ℕ, FiniteDimensional ℂ (relativeCohomology D C ρ P i)) ∧
        P.HasTrace μ (packetAverage D f)
          (eulerPoincare D C ρ P / ((m * componentCount σ : ℕ) : ℂ))

/-- The entire measure-dependent part of the Harris real tests transfers from a
single Haar normalization to every Haar measure on the norm-one section. -/
def HarrisKottwitzHaarScalingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ₀ : Measure G₁), IsHaarMeasure μ₀ →
    HarrisKottwitzRealTestsAtMeasure.{u,v,w,a,h} D C ρ μ₀ χ →
    ∀ μ : Measure G₁, IsHaarMeasure μ → HarrisKottwitzRealTestsAtMeasure.{u,v,w,a,h} D C ρ μ χ

theorem harrisKottwitzHaarScaling : HarrisKottwitzHaarScalingStatement.{u,v,w,a,h} D C ρ := by
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  intro χ μ₀ hμ₀ h₀ μ hμ
  letI := hμ₀
  letI := hμ
  let c := haarScalarFactor μ μ₀
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  have heq : μ = c • μ₀ := isMulLeftInvariant_eq_smul μ μ₀
  rw [heq]
  obtain ⟨hclasses, m, packet, f, hm, hdistinct, hmembers, hexhaustive, hindiv, havg, hEP⟩ := h₀
  let a : ℂ := ((c⁻¹ : ℝ≥0) : ℝ)
  let f' (i : Fin m) := TestFunction.scaleValues D (f i) a
  have havg' : packetAverage D f' = fun g => a * packetAverage D f g := by
    funext g
    change (m : ℂ)⁻¹ * (∑ i, a * (f i).toFun g) = a * ((m : ℂ)⁻¹ * ∑ i, (f i).toFun g)
    rw [← Finset.mul_sum, mul_left_comm]
  refine ⟨fun γ hγ => ?_, m, packet, f', hm, hdistinct, fun i => ?_,
    fun P hP => ?_, fun i => ?_, ?_, fun P hP => ?_⟩
  · obtain ⟨M⟩ := hclasses γ hγ
    exact ⟨StableClassMeasures.scaleAmbient D C M hc⟩
  · exact (isPacketMember_smul_measure_iff D C ρ (packet i) μ₀ χ hc).mpr (hmembers i)
  · exact hexhaustive P ((isPacketMember_smul_measure_iff D C ρ P μ₀ χ hc).mp hP)
  · exact ⟨hasSignedPseudoCoefficientTraces_smul_measure D C ρ (packet i) (f i) (hindiv i).1 hc,
      hasStableOrbitalValues_smul_measure D C ρ (hindiv i).2 hc⟩
  · rw [havg']
    exact hasStableOrbitalValues_smul_measure D C ρ havg hc
  · refine ⟨(hEP P hP).1, ?_⟩
    rw [havg']
    exact hasTrace_scaleValues_smul_measure D C P (hEP P hP).2 hc

end Langlands.Shimura.KottwitzReal

import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCentreMeasures
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

/-! # Stable orbital values of the compact central average -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical Pointwise TensorProduct

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Zs" => (Subgroup.center G ⊓ normOne σ : Subgroup G)
local notation "Z₁" => ↥Zs

variable [Module.Finite ℚ A]
    [MeasurableSpace ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution)]
    [BorelSpace ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution)]
    (ν : Measure ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : Continuous χ) (f : TestFunction D.rationalInvolution χ)

/-- The explicit weighted compact central average as a Harris test function. -/
def centralAverageTestFunction [IsFiniteMeasure ν] : TestFunction σ χ := by
  letI : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  letI : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let ψ : Z₁ →* ℂˣ := χ.comp (centreNormOneToCentre D)
  have hψ : Continuous ψ := hχ.comp (continuous_subtype_val.subtype_mk _)
  have hval : Continuous fun z : Z₁ => (z : G) := continuous_subtype_val
  exact
    { toFun := centralAverage Zs ν ψ f.toFun
      smooth := isSmoothReal_centralIntegral inf_le_left hval ν
        (Units.continuous_val.comp hψ.inv) f.smooth
      compact := hasCompactSupport_centralAverage_normOne inf_le_right hval ν ψ f.compact
      equivariant r g := centralAverage_mul_of_mem_center inf_le_left ν ψ (f.equivariant r) g }

/-- Haar averaging supplies covariance under the full real centre. -/
theorem isCentrallyCovariant_centralAverageTestFunction [IsFiniteMeasure ν] [IsMulLeftInvariant ν] :
    IsCentrallyCovariant D (centralAverageTestFunction D C ν hχ f) := by
  intro z g
  let avg := centralAverageTestFunction D C ν hχ f
  let s := scale σ (z : G)
  have hz₀ : (scalarPoint σ s)⁻¹ * (z : G) ∈ Subgroup.center G :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (scalarCentral σ s).2) z.2
  let z₁ : Z₁ := ⟨(normalized σ (z : G) : G), ⟨hz₀, (normalized σ (z : G)).2⟩⟩
  have hz : (z : G) = scalarPoint σ s * (z₁ : G) := (scalarPoint_mul_normalized σ (z : G)).symm
  have hχz : χ z = χ (scalarCentral σ s) * χ (centreNormOneToCentre D z₁) := by
    rw [← map_mul]
    exact congrArg χ (Subtype.ext hz)
  have h₁ (x : G) : avg.toFun ((z₁ : G) * x) =
      (χ (centreNormOneToCentre D z₁) : ℂ) * avg.toFun x :=
    centralAverage_mul_self inf_le_left ν (χ.comp (centreNormOneToCentre D)) f.toFun z₁ x
  change avg.toFun ((z : G) * g) = (χ z : ℂ) * avg.toFun g
  rw [hz, mul_assoc, avg.equivariant ⟨s, scale_mem_positiveRealScalars σ _⟩, h₁, hχz,
    Units.val_mul, mul_assoc]

/-- The compact central average has the original integrated trace on representations
with inverse central character. -/
theorem hasTrace_centralAverageTestFunction_iff [IsProbabilityMeasure ν]
    (μ : Measure G₁) [IsHaarMeasure μ] {P : RealRepresentation D C}
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) (t : ℂ) :
    P.HasTrace μ (centralAverageTestFunction D C ν hχ f).toFun t ↔ P.HasTrace μ f.toFun t := by
  rw [hasTrace_iff_integratedTestFunction, hasTrace_iff_integratedTestFunction]
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SigmaCompactSpace G₁ := inferInstance
  have heq : P.integratedTestFunction μ (centralAverageTestFunction D C ν hχ f) =
      P.integratedTestFunction μ f :=
    ContinuousLinearMap.ext fun x => integral_centralAverage_smul_action ν f μ P hP x
  rw [heq]

private theorem orbitalIntegral_centralAverage [IsFiniteMeasure ν]
    {μ : Measure G₁} {c : ℝ} (g : G) (hg : IsSemisimple D C g) (O : OrbitalMeasures D C μ g c) :
    let b : Z₁ → ℂ := fun z => (((χ (centreNormOneToCentre D z))⁻¹ : ℂˣ) : ℂ) *
      orbitalIntegral (normalized σ g) O.quotient (orbitalTest D g (fun y => f.toFun (z.val * y)))
    Integrable b ν ∧
      orbitalIntegral (normalized σ g) O.quotient
        (orbitalTest D g (centralAverageTestFunction D C ν hχ f).toFun) = ∫ z, b z ∂ν := by
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : T2Space G₁ := t2Space_normOne σ
  let : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let := O.haar
  let := O.rightInvariant
  let : O.quotient.Regular := O.compatible.regular
  let Q := orbitalQuotient D g
  let j : Q → G₁ := twistedOrbitFunction (MonoidHom.id G₁) (normalized σ g) id
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G₁) continuous_id _
      (by simpa only [twistedConj_apply, MonoidHom.id_apply] using isClosed_normalizedOrbit D C g hg)
  let : T2Space Q := hj.isEmbedding.t2Space
  let : SecondCountableTopology Q := hj.isEmbedding.secondCountableTopology
  let : SigmaCompactSpace Q := by
    have hq := leftQuotient_isOpenQuotientMap (sliceCentralizer D g)
    rw [← isSigmaCompact_univ_iff, ← Set.range_eq_univ.mpr hq.surjective]
    exact isSigmaCompact_range hq.continuous
  let Fg := orbitalTest D g f.toFun
  have hFc : Continuous Fg :=
    (continuous_of_isSmoothReal σ f.smooth).comp (continuous_const.mul continuous_subtype_val)
  have hFs : HasCompactSupport Fg := by
    dsimp only [Fg]
    rw [orbitalTest_eq_scale_smul D f g]
    exact f.compact.mono (Function.support_const_smul_subset _ _)
  let ι := centreNormOneToNormOne D
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let weight : Z₁ → ℂ := fun z => (((χ (centreNormOneToCentre D z))⁻¹ : ℂˣ) : ℂ)
  have hw : Continuous weight := Units.continuous_val.comp
    ((hχ.comp (continuous_subtype_val.subtype_mk _)).inv)
  let H : Z₁ → Q → ℂ := fun z q => weight z *
    twistedOrbitFunction (MonoidHom.id G₁) (normalized σ g)
      (orbitalTest D g (fun y => f.toFun (z.val * y))) q
  have hH (z : Z₁) (q : Q) : H z q = weight z * Fg (ι z * j q) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change weight z * f.toFun (z.val * (scalarPoint σ (scale σ g) * (j (Quotient.mk _ x)).val)) =
        weight z * f.toFun (scalarPoint σ (scale σ g) * (z.val * (j (Quotient.mk _ x)).val))
      rw [← mul_assoc, ← (Subgroup.mem_center_iff.mp z.property.1 _), mul_assoc]
  have hHc : Continuous (Function.uncurry H) := by
    have he : Function.uncurry H = fun p : Z₁ × Q => weight p.1 * Fg (ι p.1 * j p.2) :=
      funext fun p => hH p.1 p.2
    rw [he]
    exact (hw.comp continuous_fst).mul
      (hFc.comp ((hι.comp continuous_fst).mul (hj.continuous.comp continuous_snd)))
  let S : Set G₁ := Set.range (fun z : Z₁ => (ι z)⁻¹) * tsupport Fg
  have hS : IsCompact S := (isCompact_range hι.inv).mul hFs
  have hHs : HasCompactSupport (Function.uncurry H) := by
    refine HasCompactSupport.intro (isCompact_univ.prod (hj.isCompact_preimage hS)) ?_
    intro p hp
    by_contra hn
    change H p.1 p.2 ≠ 0 at hn
    rw [hH] at hn
    have hne : Fg (ι p.1 * j p.2) ≠ 0 := right_ne_zero_of_mul hn
    apply hp
    exact ⟨Set.mem_univ _, Set.mem_mul.mpr
      ⟨(ι p.1)⁻¹, ⟨p.1, rfl⟩, ι p.1 * j p.2, subset_tsupport Fg hne, inv_mul_cancel_left _ _⟩⟩
  have hint : Integrable (Function.uncurry H) (ν.prod O.quotient) :=
    hHc.integrable_of_hasCompactSupport hHs
  have houter (z : Z₁) : (∫ q, H z q ∂O.quotient) = weight z *
      orbitalIntegral (normalized σ g) O.quotient
        (orbitalTest D g (fun y => f.toFun (z.val * y))) :=
    integral_const_mul _ _
  have havg (q : Q) :
      twistedOrbitFunction (MonoidHom.id G₁) (normalized σ g)
        (orbitalTest D g (centralAverageTestFunction D C ν hχ f).toFun) q =
      ∫ z, H z q ∂ν := by
    induction q using Quotient.inductionOn with
    | h x => rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · exact hint.integral_prod_left.congr (Filter.Eventually.of_forall houter)
  · unfold orbitalIntegral twistedOrbitalIntegral
    simp_rw [havg]
    calc
      (∫ q, ∫ z, H z q ∂ν ∂O.quotient) = ∫ z, ∫ q, H z q ∂O.quotient ∂ν :=
        (integral_integral_swap hint).symm
      _ = _ := by simp_rw [houter]; rfl

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type*} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- If the stable orbital formula holds at each compact central translate of `γ`,
it holds at `γ` for the averaged test. -/
theorem hasStableOrbitalValuesAt_centralAverageTestFunction [IsProbabilityMeasure ν]
    (hρ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    {μ : Measure G₁} {γ : G}
    (hf : ∀ z : Z₁, HasStableOrbitalValuesAt D C ρ μ f.toFun (z.val * γ)) :
    HasStableOrbitalValuesAt D C ρ μ (centralAverageTestFunction D C ν hχ f).toFun γ := by
  intro P
  let avg := centralAverageTestFunction D C ν hχ f
  let weight : Z₁ → ℂ := fun z => (((χ (centreNormOneToCentre D z))⁻¹ : ℂˣ) : ℂ)
  let B (i : Fin P.size) (z : Z₁) := weight z *
    orbitalIntegral (normalized σ (P.representatives i)) (P.orbital i).quotient
      (orbitalTest D (P.representatives i) (fun y => f.toFun (z.val * y)))
  have hB (i : Fin P.size) := orbitalIntegral_centralAverage D C ν hχ f
    (P.representatives i) (P.semisimple i) (P.orbital i)
  have havg : stableOrbitalIntegral D C P avg.toFun =
      ∫ z, weight z * stableOrbitalIntegral D C (P.centreTranslate D C z) f.toFun ∂ν := by
    simp_rw [P.stableOrbitalIntegral_centreTranslate D C]
    unfold stableOrbitalIntegral
    conv_lhs =>
      enter [2, i, 2]
      rw [(hB i).2]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change centralizerSign D C (P.representatives i) * B i z = _
      dsimp only [B]
      ring
    · intro i _
      exact ((hB i).1 : Integrable (B i) ν).const_mul _
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hzero (z : Z₁) :
        stableOrbitalIntegral D C (P.centreTranslate D C z) f.toFun = 0 :=
      (hf z (P.centreTranslate D C z)).1
        (fun e => he ((isElliptic_centreNormOne_mul_iff D C z γ).mp e))
    rw [havg]
    simp_rw [hzero, mul_zero, integral_zero]
  · have hvalue (z : Z₁) :
        weight z * stableOrbitalIntegral D C (P.centreTranslate D C z) f.toFun =
          compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W)
            (D.coefficientRepresentation ρ γ) / (((P.compactForm he).measure Set.univ).toReal : ℂ) := by
      let e := (isElliptic_centreNormOne_mul_iff D C z γ).mpr he
      have hvol : ((P.centreTranslate D C z).compactForm e).measure Set.univ =
          (P.compactForm he).measure Set.univ :=
        (P.compactForm he).centreTranslate_volume D C z
      have hact : D.coefficientRepresentation ρ (z.val * γ) =
          (χ (centreNormOneToCentre D z) : ℂ) • D.coefficientRepresentation ρ γ := by
        rw [map_mul]
        apply LinearMap.ext
        intro x
        exact hρ (centreNormOneToCentre D z) (D.coefficientRepresentation ρ γ x)
      have hunit : weight z * (χ (centreNormOneToCentre D z) : ℂ) = 1 := by
        dsimp only [weight]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [(hf z (P.centreTranslate D C z)).2 e,
        compactFormSign_centreNormOne_mul D C, hvol, hact, map_smul, smul_eq_mul]
      rw [← mul_div_assoc, mul_left_comm, ← mul_assoc (weight z), hunit, one_mul]
    rw [havg]
    simp_rw [hvalue, integral_const, probReal_univ, one_smul]

/-- Averaging with inverse central character weight preserves the stable orbital formula
on semisimple stable classes. -/
theorem hasStableOrbitalValues_centralAverageTestFunction [IsProbabilityMeasure ν]
    (hρ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    {μ : Measure G₁} (hf : HasStableOrbitalValues D C ρ μ f.toFun) :
    HasStableOrbitalValues D C ρ μ (centralAverageTestFunction D C ν hχ f).toFun := by
  apply hasStableOrbitalValues_of_hasStableOrbitalValuesAt D C ρ
  intro γ hγ
  apply hasStableOrbitalValuesAt_centralAverageTestFunction D C ν hχ f ρ hρ
  intro z P
  exact (hf _ (isSemisimple_centreNormOne_mul D C z hγ) P).2

end Langlands.Shimura.KottwitzReal

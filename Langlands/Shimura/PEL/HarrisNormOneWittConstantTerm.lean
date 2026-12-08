import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.Shimura.PEL.HarrisNormOneWittUnfolding

/-! # The constant-term criterion for non-elliptic Witt orbital integrals -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis.Distribution.RenardHecke
open scoped Classical ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P₀" => harrisNormOneParabolic D C
local notation "L₀" => harrisNormOneWittLevi D C
local notation "M" => harrisRealNormalizedLevi D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "K" => harrisNormOneCompact D C
local notation "AP" => Multiplicative ℝ
local notation "j" => harrisNormOneWittLeviInclusion D C
local notation "ι" => harrisNormOneWittUnipotentInclusion D C
local notation "μN" => harrisRealUnipotentHaar D C
local notation "X" => M × (N × K)
local notation "θ" => MonoidHom.id G₁

private local instance : MeasurableSpace AP := borel _
private local instance : BorelSpace AP := ⟨rfl⟩
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

/-- The \(N\)-integral of a test function at a Witt Levi point after conjugation
of the function by an element of the right compact factor. -/
def harrisNormOneWittConstantTerm (b : G₁ → ℂ) (l : AP × M) (k : K) : ℂ :=
  ∫ n : N, b (k.val⁻¹ * (j l * ι n) * k.val) ∂μN

/-- Radical integrability dominated uniformly under left and right translations
from any two compact subsets of the signed norm-one group. -/
def HasHarrisNormOneWittRadicalMajorants (b : G₁ → ℂ) : Prop :=
  ∀ L R : Set G₁, IsCompact L → IsCompact R →
    ∃ B : N → ℝ, Integrable B μN ∧
      ∀ l ∈ L, ∀ q ∈ R, ∀ n : N, ‖b (l * ι n * q)‖ ≤ B n

variable [Module.Finite ℚ A]
variable (b : normOne D.rationalInvolution → ℂ) (hb : Continuous b)
  (hdom : HasHarrisNormOneWittRadicalMajorants D C b)
  (hvan : ∀ l k, harrisNormOneWittConstantTerm D C b l k = 0)

omit [Module.Finite ℚ A] in
private theorem wittRepresentative_in_levi_range
    {γ : D.rationalInvolution.Points ℝ} (R : HarrisWittLeviRepresentative D C γ) :
    ∃ l : AP × M, j l = normalized σ (R.conjugator.val⁻¹ * γ * R.conjugator.val) := by
  let y := normalized σ (R.conjugator.val⁻¹ * γ * R.conjugator.val)
  have hp : R.point ∈ P₀ := by
    change scale σ (R.point : G) = 1
    rw [R.point_eq, scale_normOne σ y]
  let p : L₀ := ⟨⟨R.point, hp⟩, R.point_mem⟩
  obtain ⟨l, hl⟩ := (harrisNormOneWittLeviProduct D C).surjective p
  refine ⟨l, Subtype.ext ?_⟩
  change (((harrisNormOneWittLeviProduct D C l).val.val : _) : G) = y.val
  rw [hl]
  exact R.point_eq

include hb hdom hvan in
private theorem wittRepresentative_orbitalValues
    {γ : D.rationalInvolution.Points ℝ} (R : HarrisWittLeviRepresentative D C γ)
    {μ : Measure G₁} [IsHaarMeasure μ]
    (μH : Measure (sliceCentralizer D (R.conjugator.val⁻¹ * γ * R.conjugator.val)))
    [IsHaarMeasure μH] [IsMulRightInvariant μH]
    (ν : Measure (orbitalQuotient D (R.conjugator.val⁻¹ * γ * R.conjugator.val)))
    (hν : IsCompatible (sliceCentralizer D (R.conjugator.val⁻¹ * γ * R.conjugator.val)) μ μH ν) :
    Integrable (twistedOrbitFunction θ (normalized σ (R.conjugator.val⁻¹ * γ * R.conjugator.val)) b) ν ∧
      orbitalIntegral (normalized σ (R.conjugator.val⁻¹ * γ * R.conjugator.val)) ν b = 0 := by
  let δ := R.conjugator.val⁻¹ * γ * R.conjugator.val
  let y := normalized σ δ
  let J := harrisNormOneCompactLeviCentralizer D C δ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_harrisNormOneCompact D C)
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G₁))
  have hι := isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C
  let : LocallyCompactSpace N := hι.locallyCompactSpace
  let : SecondCountableTopology N := hι.isEmbedding.secondCountableTopology
  let hM := (isEmbedding_harrisNormOneWittLeviInclusion D C).comp
    (isEmbedding_prodMkRight (Y := M) (1 : AP))
  let : SecondCountableTopology M := hM.secondCountableTopology
  let : T2Space M := hM.t2Space
  let : LocallyCompactSpace M := inferInstance
  let : LocallyCompactSpace K := inferInstance
  let : CompactSpace J := isCompact_iff_compactSpace.mp
    (isClosed_harrisNormOneCompactLeviCentralizer D C δ).isCompact
  let μJ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts J)
  let : IsProbabilityMeasure μJ := isProbabilityMeasure_haarMeasure_top
  let μA : Measure AP := haar
  let μM : Measure M := haar
  let μK : Measure K := haar
  let : IsHaarMeasure μN := isHaarMeasure_harrisRealUnipotentHaar D C
  let Q := harrisNormOneWittConstantTermCoordinates D C R
  let o := twistedOrbitFunction θ y id
  let μX : Measure X := μM.prod ((μN).prod μK)
  have hQc : Continuous Q := continuous_harrisNormOneWittConstantTermCoordinates D C R
  have ho : Measurable o := by
    apply Continuous.measurable
    apply (leftQuotient_isOpenQuotientMap (sliceCentralizer D δ)).isQuotientMap.continuous_iff.mpr
    change Continuous (fun g : G₁ => g⁻¹ * y * g)
    fun_prop
  obtain ⟨c, _, hmap⟩ :=
    exists_pos_map_harrisNormOneWittConstantTermCoordinates D C R μ μH ν hν μA μM μJ μK
  change ν.map o = c • μX.map Q at hmap
  let l (x : M × K) := x.2.val⁻¹ * ((j (1, x.1))⁻¹ * y * j (1, x.1))
  have hj : Continuous (fun m : M => j (1, m)) := hM.continuous
  have hl : Continuous l := by
    have hm : Continuous (fun x : M × K => j (1, x.1)) := hj.comp continuous_fst
    have hk : Continuous (fun x : M × K => x.2.val) := continuous_subtype_val.comp continuous_snd
    exact hk.inv.mul ((hm.inv.mul continuous_const).mul hm)
  have hk : Continuous (fun k : K => k.val) := continuous_subtype_val
  obtain ⟨B, hB, hbound⟩ := hdom (Set.range l) (Set.range (fun k : K => k.val))
    (isCompact_range hl) (isCompact_range hk)
  have hNK : Integrable (fun x : N × K => B x.1) ((μN).prod μK) := hB.comp_fst μK
  have hMaj : Integrable (fun x : X => B x.2.1) μX := hNK.comp_snd μM
  have hf : Integrable (fun x => b (Q x)) μX := by
    refine hMaj.mono' (hb.comp hQc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hx := hbound (l (x.1, x.2.2)) (Set.mem_range_self _) x.2.2.val (Set.mem_range_self _) x.2.1
    change ‖b (x.2.2.val⁻¹ * ((j (1, x.1))⁻¹ * y * j (1, x.1) * ι x.2.1) * x.2.2.val)‖ ≤ B x.2.1
    simpa only [l, mul_assoc] using hx
  have hInner (m : M) (k : K) :
      (∫ n : N, b (Q (m, n, k)) ∂μN) = 0 := by
    obtain ⟨a, ha⟩ := wittRepresentative_in_levi_range D C R
    change j a = y at ha
    have he : j ((1, m)⁻¹ * a * (1, m)) = (j (1, m))⁻¹ * y * j (1, m) := by
      simp only [map_mul, map_inv, ha]
    have hz := hvan ((1, m)⁻¹ * a * (1, m)) k
    unfold harrisNormOneWittConstantTerm at hz
    rw [he] at hz
    exact hz
  have hzero : (∫ x, b (Q x) ∂μX) = 0 := by
    change (∫ x, b (Q x) ∂μM.prod ((μN).prod μK)) = 0
    rw [integral_prod (fun x => b (Q x)) hf]
    have haz : ∀ᵐ m ∂μM, (∫ x : N × K, b (Q (m, x)) ∂(μN).prod μK) = 0 := by
      filter_upwards [hf.prod_right_ae] with m hm
      rw [integral_prod_symm (fun x : N × K => b (Q (m, x))) hm]
      simp only [hInner, integral_zero]
    exact (integral_congr_ae haz).trans (integral_zero M ℂ)
  have hQm : Measurable Q := hQc.measurable
  have hbi : Integrable b (μX.map Q) :=
    (integrable_map_measure hb.aestronglyMeasurable hQm.aemeasurable).mpr hf
  have hbo : Integrable b (ν.map o) := by
    rw [hmap]
    exact hbi.smul_measure_nnreal
  have hcomp : b ∘ o = twistedOrbitFunction θ y b := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  change Integrable (twistedOrbitFunction θ y b) ν ∧
    (∫ q, twistedOrbitFunction θ y b q ∂ν) = 0
  rw [← hcomp]
  refine ⟨hbo.comp_measurable ho, ?_⟩
  change (∫ q, b (o q) ∂ν) = 0
  rw [← integral_map ho.aemeasurable hb.aestronglyMeasurable, hmap,
    integral_smul_nnreal_measure, integral_map hQm.aemeasurable hb.aestronglyMeasurable, hzero,
    smul_zero]

include hb hdom hvan in
/-- A continuous test with compact-uniform radical majorants and zero Witt
constant terms has absolutely convergent zero non-elliptic orbital integrals. -/
theorem orbitalValues_of_harrisNormOneWittConstantTerms
    {μ : Measure G₁} [IsHaarMeasure μ]
    (γ : G) (hγ : IsRegularSemisimple D C γ) (he : ¬ IsElliptic D C γ)
    (c : ℝ) (O : OrbitalMeasures D C μ γ c) :
    Integrable (twistedOrbitFunction θ (normalized σ γ) b) O.quotient ∧
      orbitalIntegral (normalized σ γ) O.quotient b = 0 := by
  obtain ⟨R⟩ := nonempty_harrisWittLeviRepresentative D C γ hγ he
  let a := normalized σ γ
  let x := R.conjugator
  let H (z : G₁) := twistedCentralizer θ z
  let Q (z : G₁) := LeftQuotient (H z)
  let measurableH (z : G₁) : MeasurableSpace (H z) := borel (H z)
  let borelH (z : G₁) : BorelSpace (H z) := ⟨rfl⟩
  let measurableQ (z : G₁) : MeasurableSpace (Q z) := borel (Q z)
  let borelQ (z : G₁) : BorelSpace (Q z) := ⟨rfl⟩
  let : IsHaarMeasure O.centralizer := O.haar
  let : IsMulRightInvariant O.centralizer := O.rightInvariant
  have htransport (z : G₁) (hz : z = twistedConj θ x a)
      (hW : ∀ (η : Measure (H z)) [IsHaarMeasure η] [IsMulRightInvariant η]
        (ν : Measure (Q z)), IsCompatible (H z) μ η ν →
          Integrable (twistedOrbitFunction θ z b) ν ∧ orbitalIntegral z ν b = 0) :
      Integrable (twistedOrbitFunction θ a b) O.quotient ∧ orbitalIntegral a O.quotient b = 0 := by
    subst z
    let eH := twistedCentralizerConj θ x a
    let eQ := twistedQuotientConj θ x a
    let η := O.centralizer.map eH
    let ν := O.quotient.map eQ
    let : IsHaarMeasure η := eH.isHaarMeasure_map O.centralizer
    let : IsMulRightInvariant η :=
      map_twistedCentralizerConj_isMulRightInvariant_borel θ x a O.centralizer
    obtain ⟨hI, hZ⟩ := hW η ν
      (isCompatible_twistedQuotientConj_borel θ x a O.centralizer μ O.quotient O.compatible)
    have heq : twistedOrbitFunction θ (twistedConj θ x a) b ∘ eQ = twistedOrbitFunction θ a b := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        change b ((x⁻¹ * g)⁻¹ * (x⁻¹ * a * x) * (x⁻¹ * g)) = b (g⁻¹ * a * g)
        congr 1
        group
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact (integrable_map_equiv eQ.toMeasurableEquiv _).mp hI
    · exact (twistedOrbitalIntegral_twistedQuotientConj θ x a O.quotient b).symm.trans hZ
  refine htransport (normalized σ (x.val⁻¹ * γ * x.val)) (normalized_conj D x γ) ?_
  intro η _ _ ν hν
  exact wittRepresentative_orbitalValues D C b hb hdom hvan R η ν hν

end Langlands.Shimura.KottwitzReal

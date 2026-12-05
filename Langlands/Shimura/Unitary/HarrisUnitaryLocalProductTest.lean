import Langlands.Shimura.Unitary.HarrisUnitaryCompactCoordinates
import Langlands.Shimura.Unitary.HarrisUnitaryProductCohomology
import Langlands.LinearAlgebra.FiniteRankTensorTrace
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar

/-!
# The product of normalized local unitary character tests

The product of the definite-place characters is the character of the tensor
of the local types. Their denominators are accounted for by normalizing the
Haar measure on the compact complement.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported ENNReal TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance] complexGroup_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}
set_option hygiene false in
local notation "e" => harrisCompactCoordinates (n := n) (d := d)

/-- The definite matrix unitary group is compact. -/
theorem compactSpace_harrisDefiniteFactor : CompactSpace D := by
  let : CompactSpace (harrisFactorComplement n true) := compactSpace_harrisFactorComplement
  let q : {i : Bool // i ≠ true} := ⟨false, Bool.false_ne_true⟩
  let equiv := harrisCompactCoordinates (n := n) (I := Bool) (d := true)
  exact Function.Surjective.compactSpace ((continuous_apply q).comp equiv.continuous)
    fun x => ⟨equiv.symm (fun _ => x), congrFun (equiv.apply_symm_apply (fun _ => x)) q⟩

/-- The character of a type presented as a tensor of the definite local types. -/
theorem harrisCompactCharacter_eq_prod {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : Representation ℂ Kc A)
    (τ : ∀ i, Representation ℂ D (V i)) (T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] A)
    (hT : ∀ c, T.conj (PiTensorProduct.map fun i => τ i (e c i)) = ρ c) (c : Kc) :
    ρ.character c = ∏ i, (τ i).character (e c i) := by
  simp only [Representation.character, ← hT c, LinearMap.trace_conj']
  exact Langlands.trace_map_piTensorProduct (fun i => τ i (e c i))

section Measures

private local instance : SecondCountableTopology (MatrixAlgebra n) :=
  inferInstanceAs (SecondCountableTopology (Unit → Fin n → Fin n → ℂ))

private local instance : SecondCountableTopology (MatrixAlgebra n)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

private local instance : SecondCountableTopology (ComplexGroup n) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

private local instance : SecondCountableTopology D :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance : SecondCountableTopology G₁ :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Kc] [BorelSpace Kc]
  (ν : J → Measure D)

/-- The product of the local measures in the definite coordinates. -/
def harrisCompactPlaceHaar : Measure Kc := (Measure.pi ν).map (e).symm

variable [∀ i, (ν i).IsHaarMeasure]

theorem isHaarMeasure_harrisCompactPlaceHaar : (harrisCompactPlaceHaar ν).IsHaarMeasure := by
  let : CompactSpace D := compactSpace_harrisDefiniteFactor
  exact (e).symm.isHaarMeasure_map (Measure.pi ν)

theorem harrisCompactPlaceHaar_univ : harrisCompactPlaceHaar ν Set.univ = ∏ i, ν i Set.univ := by
  let : CompactSpace D := compactSpace_harrisDefiniteFactor
  have he : Measurable ((e).symm : (J → D) → Kc) := (e).symm.continuous.measurable
  rw [harrisCompactPlaceHaar, Measure.map_apply he MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]

set_option hygiene false in
local notation "μC" => harrisCompactPlaceHaar ν
set_option hygiene false in
local notation "mass" => μC Set.univ

/-- Probability Haar on the complement, obtained by normalizing its product measure. -/
def harrisCompactPlaceProbabilityHaar : Measure Kc := mass⁻¹ • μC

private theorem harrisCompactPlaceHaar_mass_ne_zero : mass ≠ 0 := by
  let : (μC).IsHaarMeasure := isHaarMeasure_harrisCompactPlaceHaar ν
  exact NeZero.ne _

private theorem harrisCompactPlaceHaar_mass_ne_top : mass ≠ ∞ := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  let : (μC).IsHaarMeasure := isHaarMeasure_harrisCompactPlaceHaar ν
  exact isCompact_univ.measure_lt_top.ne

theorem isHaarMeasure_harrisCompactPlaceProbabilityHaar :
    (harrisCompactPlaceProbabilityHaar ν).IsHaarMeasure := by
  let : (μC).IsHaarMeasure := isHaarMeasure_harrisCompactPlaceHaar ν
  exact IsHaarMeasure.smul μC (ENNReal.inv_ne_zero.mpr (harrisCompactPlaceHaar_mass_ne_top ν))
    (ENNReal.inv_ne_top.mpr (harrisCompactPlaceHaar_mass_ne_zero ν))

theorem isProbabilityMeasure_harrisCompactPlaceProbabilityHaar :
    IsProbabilityMeasure (harrisCompactPlaceProbabilityHaar ν) := by
  refine ⟨?_⟩
  rw [harrisCompactPlaceProbabilityHaar, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (harrisCompactPlaceHaar_mass_ne_zero ν) (harrisCompactPlaceHaar_mass_ne_top ν)]

theorem isInvInvariant_harrisCompactPlaceProbabilityHaar :
    (harrisCompactPlaceProbabilityHaar ν).IsInvInvariant := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  let := isHaarMeasure_harrisCompactPlaceProbabilityHaar ν
  let := isProbabilityMeasure_harrisCompactPlaceProbabilityHaar ν
  exact Langlands.HarmonicAnalysis.Distribution.RenardHecke.isInvInvariant_of_compact _

section Test

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK)) (hξ : IsHarrisUnitaryDifferential ξK ξ)
  (f : C_c(G₁, ℂ))

/-- On the original product Haar measure, the coefficient product test carries the inverse
volume of the compact part. -/
def harrisUnitaryLocalProductTest : C_c(G₀, ℂ) :=
  ((mass⁻¹).toReal : ℂ) • harrisUnitaryCoefficientProductTest M hξ f

set_option maxHeartbeats 450000 in
/-- With a tensor presentation of the complement type, the test is the product of the
distinguished test and the volume-normalized local characters. -/
theorem harrisUnitaryLocalProductTest_apply_product
    {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (τ : ∀ i, Representation ℂ D (V i))
    (T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] M.toSubmodule)
    (hT : ∀ c, T.conj (PiTensorProduct.map fun i => τ i (e c i)) = M.toRepresentation c)
    (a : G₁) (c : Kc) :
    harrisUnitaryLocalProductTest ν M hξ f (harrisUnitaryProductEquiv (a, c)) =
      f a * ∏ i, (τ i).character (e c i) / ((ν i Set.univ).toReal : ℂ) := by
  have hm : ((mass).toReal : ℂ) = ∏ i, ((ν i Set.univ).toReal : ℂ) := by
    rw [harrisCompactPlaceHaar_univ, ENNReal.toReal_prod, Complex.ofReal_prod]
  change ((mass⁻¹).toReal : ℂ) * harrisUnitaryCoefficientProductTest M hξ f
    (harrisUnitaryProductEquiv (a, c)) = _
  rw [harrisUnitaryCoefficientProductTest_apply_product,
    harrisCompactCharacter_eq_prod M.toRepresentation τ T hT,
    ENNReal.toReal_inv, Complex.ofReal_inv, hm, Finset.prod_div_distrib, div_eq_mul_inv]
  ac_rfl

variable [MeasurableSpace G₀] [BorelSpace G₀] (μU : Measure G₁)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (σ : G₀ → E →L[ℂ] E)

set_option maxHeartbeats 500000 in
/-- Moving the volume denominators from the test to the compact Haar measure preserves the
entire integrated operator and its trace. -/
theorem hasTrace_harrisUnitaryLocalProductTest_iff {t : ℂ} :
    HasTrace σ (harrisUnitaryProductHaar μU μC) (harrisUnitaryLocalProductTest ν M hξ f) 1 t ↔
    HasTrace σ (harrisUnitaryProductHaar μU (harrisCompactPlaceProbabilityHaar ν))
      (harrisUnitaryCoefficientProductTest M hξ f) 1 t := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  let : (μC).IsHaarMeasure := isHaarMeasure_harrisCompactPlaceHaar ν
  let q := mass⁻¹
  have hq₀ : q ≠ 0 := ENNReal.inv_ne_zero.mpr (harrisCompactPlaceHaar_mass_ne_top ν)
  have hqTop : q ≠ ∞ := ENNReal.inv_ne_top.mpr (harrisCompactPlaceHaar_mass_ne_zero ν)
  have hqR : q.toReal ≠ 0 := (ENNReal.toReal_ne_zero).2 ⟨hq₀, hqTop⟩
  have hm : harrisUnitaryProductHaar μU (harrisCompactPlaceProbabilityHaar ν) =
      q • harrisUnitaryProductHaar μU μC := by
    have he : Measurable (harrisUnitaryProductEquiv : G₁ × Kc → G₀) :=
      (harrisUnitaryProductEquiv (n := n) (d := d)).continuous.measurable
    change (μU.prod (q • μC)).map (harrisUnitaryProductEquiv (n := n) (d := d)) =
      q • (μU.prod μC).map (harrisUnitaryProductEquiv (n := n) (d := d))
    rw [Measure.prod_smul_right, Measure.map_smul q he.aemeasurable]
  let F (x : E) (g : G₀) := harrisUnitaryCoefficientProductTest M hξ f g • σ g ((1 : E →L[ℂ] E) x)
  have hF (x : E) :
      (fun g => harrisUnitaryLocalProductTest ν M hξ f g • σ g ((1 : E →L[ℂ] E) x)) =
        q.toReal • F x := by
    funext g
    change (((q.toReal : ℂ) * harrisUnitaryCoefficientProductTest M hξ f g) •
      σ g ((1 : E →L[ℂ] E) x)) = q.toReal • F x g
    rw [mul_smul, Complex.coe_smul]
  have hIntegral (x : E) :
      integral (harrisUnitaryProductHaar μU μC) (q.toReal • F x) =
        q.toReal • integral (harrisUnitaryProductHaar μU μC) (F x) :=
    MeasureTheory.integral_smul q.toReal (F x)
  simp only [HasTrace, hm, hF, integrable_smul_iff hqR, integrable_smul_measure hq₀ hqTop,
    hIntegral, integral_smul_measure]
  rfl

end Test
end Measures

end Langlands.Shimura

import Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison
import Langlands.Covering.KazhdanPatterson.KPIwahoriComparisonSection
import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalKernelEvaluation
import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity

/-! # The finite-place longest-cell comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField Langlands.Global _root_.MeasureTheory Filter
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {H : ∀ v, Subgroup (D.localCocycle v).Extension}
  (hH : IsKPLocalMaximalAbelianFamily D H)

include hH

/-- The tame level, the inducing character and the additive character satisfy the
longest-cell comparison hypotheses at almost every place. -/
theorem eventually_kpLocalSphericalComparison
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ)
    (hω : letI := D.adelicTopology; Continuous ω')
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) :
    ∀ᶠ v in cofinite, v ∈ kpNumberFieldTamePlaces n ∧
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
      D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v ∧
      (∀ m : H v, m.val ∈ D.liftedLevel v → kpLocalSphericalCharacter D H hB ω' v m = 1) ∧
      ∀ x ∈ kpNumberFieldIntegralRings (K := K) v, ψ (kpAdeleSingle v x) = 1 := by
  have hψ' : ∀ᶠ v in cofinite, ¬ ∃ x ∈ kpNumberFieldIntegralRings (K := K) v,
      ψ (kpAdeleSingle v x) ≠ 1 :=
    eventually_cofinite.mpr ((finite_setOf_kpAdeleSingle_ne_one ψ hψ).subset
      fun _ h => Classical.not_not.mp h)
  filter_upwards [eventually_kpLocalSphericalCharacter_eq_one D H hH hB ω' hω,
    hOpen, hH.2.2.2, hψ'] with v hv hL hT hψv
  exact ⟨hv.1, hL, hT, hv.2, fun x hx => not_not.mp fun h => hψv ⟨x, hx, h⟩⟩

section FinitePlace

variable (hA : ∀ a : A, a ^ n = 1) (p : Langlands.Global.FinitePlace K)

local notation "v" => (Sum.inl p : NumberFieldPlace K)
local notation "F" => placeCompletion K v
local notation "E" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "W" => permutationInversions r (Fin.revPerm (n := r))⁻¹
local notation "T" => kpLocalTorusPreimage D v
local notation "I" => kpLocalLiftedIwahori D p
local notation:max "N" Y:max =>
  kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y)
local notation "w₀" => sectionMap (D.localCocycle v)
  (GroupScheme.GeneralLinear.permGL F (Fin.revPerm (n := r)))

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- The kernel-coefficient identity at a finite place follows from the indicated
ratio of the long intertwiners of the spherical and longest-cell sections. -/
theorem kpLocalSphericalWhittaker_of_liftedIwahori
    {χ : H v →* ℂˣ} (hv : v ∈ kpNumberFieldTamePlaces n)
    (hOpen : IsOpen (D.liftedLevel v : Set E))
    (hπ : Continuous (projection (D.localCocycle v)))
    (hT : D.liftedLevel v ⊓ T ≤ H v)
    (hχ : ∀ m : H v, m.val ∈ D.liftedLevel v → χ m = 1)
    (μ : Measure F) (hμ : IsKPPlaceHaar v μ)
    (ψ : AddChar F Circle) (hψ : Continuous ψ)
    (hψO : ∀ x ∈ kpNumberFieldIntegralRings (K := K) v, ψ x = 1)
    (t : ℂ)
    (hIf : ∀ g : E, Integrable (fun Y : W → F =>
      kpLocalSphericalVector D hA v (H v) χ (w₀⁻¹ * N Y * g)) (Measure.pi fun _ => μ))
    (hIe : ∀ g : E, Integrable (fun Y : W → F =>
      kpLocalLongestCellSection D hA v (H v) I χ (w₀⁻¹ * N Y * g)) (Measure.pi fun _ => μ))
    (hI : ∀ g, kpLocalLongIntertwiningIntegral D hA v μ
      (kpLocalSphericalVector D hA v (H v) χ) g =
      t * kpLocalLongIntertwiningIntegral D hA v μ (kpLocalLongestCellSection D hA v (H v) I χ) g)
    (c : E → ℂ) (hc : ∀ (m : H v) (u : E), u ∈ T → c (m.val * u) = (χ m : ℂ)⁻¹ * c u)
    (hker : IsKPLocalLongKernelCoefficient D hA v μ ψ (H v) χ c) :
    ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf T)),
      c (Quotient.out x).1 * kpLocalJacquetIntegral D hA v μ ψ
        (kpLocalSphericalVector D hA v (H v) χ) (Quotient.out x).1 = t * c 1 := by
  let : μ.IsAddHaarMeasure := hμ.1
  let : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  let : SecondCountableTopology F := (isEmbedding_kpAdeleSingle v).secondCountableTopology
  let : LocallyCompactSpace F :=
    (isCompact_kpNumberFieldIntegralRings_inl p).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_kpNumberFieldIntegralRings v).mem_nhds (kpNumberFieldIntegralRings v).zero_mem)
  have hI₀ := kpLocalLiftedIwahori_le_liftedLevel D p
  have hIo := isOpen_kpLocalLiftedIwahori D p hOpen hπ
  have hf := kpLocalSphericalVector_mem_kpLocalInducedFunctions D hA v hv (hH.1 v) hχ hOpen
  have he := kpLocalLongestCellSection_mem_kpLocalInducedFunctions D hA v hv (hH.1 v) hI₀ hχ hIo
  obtain ⟨_, hJe, hJ₁, hJ₀⟩ := kpLocalLongestCellSection_integral_values D hA v hv (hH.1 v)
    (by simpa only [inf_comm] using hT) hI₀ hχ
    (exists_lowerTriangular_mul_integral_upperUnipotent_of_mem_kpLocalLiftedIwahori D p hv)
    (kpLocalUpperUnipotentLift_mem_kpLocalLiftedIwahori D p hA hv) μ hμ.2 ψ hψO
  have hξ : Continuous (fun Y : W → F =>
      ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)) :=
    continuous_subtype_val.comp (hψ.comp
      ((continuous_simpleRootEntrySum.comp (continuous_weylInversionMatrix Fin.revPerm)).neg))
  exact kpLocalSphericalWhittaker_of_comparisonSection D hA v μ ψ
    (finite_kpLocalTorusCosets D hH hA v) hf he t hIf hIe hξ.aestronglyMeasurable hJe hI hJ₁ hJ₀ c hc hker

end FinitePlace

end Langlands.KazhdanPatterson

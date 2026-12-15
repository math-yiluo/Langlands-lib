import Langlands.Covering.KazhdanPatterson.KPComplexJacquetTransfer
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueCompactAverage
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueRationalInvariance
import Langlands.Covering.KazhdanPatterson.KPThetaResidueContinuity
import Langlands.Covering.KazhdanPatterson.BorelWhittakerCompactAverage
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding

/-! # Unitary averages of global Whittaker coefficients -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Covering.CentralCover
open Langlands.CompactRepresentativeWeights Langlands.Analysis.CompactHeightAverage

universe u v
section Test

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
  (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (m : Measure B) [IsFiniteMeasure m]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

include hc hl hlrat hψ hψK

set_option maxHeartbeats 650000 in
/-- The Whittaker coefficient of a right average pairs the weight with a single
continuous function on the averaging subgroup. -/
theorem exists_borelWhittakerCoefficient_compact_test
    {φ : E → ℂ} (hφ : φ ∈ continuousRationalInvariantFunctions s) (g : E) :
    ∃ u : C(B, ℂ), u 1 = borelWhittakerCoefficient U ψ φ g ∧
      ∀ a : C(B, ℂ), coverRightCompactKernelAverage B m a φ ∈
        continuousRationalInvariantFunctions s →
        borelWhittakerCoefficient U ψ (coverRightCompactKernelAverage B m a φ) g =
          ∫ b, a b * u b ∂m := by
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  let D := patternAdeleDomain K fullUpperPattern fullUpperTransitive (r := r)
  let ν := (patternAdeleMeasure K fullUpperPattern fullUpperTransitive (r := r) μ).restrict D
  have : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    unfold D
    rw [patternAdeleMeasure_domain K _ _ μ hμ]
    exact ENNReal.one_ne_top
  let X := FullUpper (Adeles K) r
  let χ : X → ℂ := fun x => ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
  have hχ : Continuous χ := by
    refine continuous_subtype_val.comp (hψ.comp (continuous_neg.comp ?_))
    exact continuous_simpleRootEntrySum.comp
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  let F : C(X × B, ℂ) := ⟨fun z => φ (l z.1.val * g * z.2) * χ z.1,
    (hφ.1.comp (((hc.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd))).mul (hχ.comp continuous_fst)⟩
  let H := F.curry
  have hI : Integrable H ν := by
    obtain ⟨C, hC, hD⟩ := patternAdeleDomain_subset_compact K fullUpperPattern
      fullUpperTransitive (r := r)
    have hmeas : AEStronglyMeasurable H ν := by
      let := borel (C(B, ℂ))
      have : BorelSpace (C(B, ℂ)) := ⟨rfl⟩
      rw [aestronglyMeasurable_iff_aemeasurable_separable]
      refine ⟨H.continuous.aemeasurable, H '' C, (hC.image H.continuous).isSeparable, ?_⟩
      exact (ae_restrict_iff' (measurableSet_patternAdeleDomain K _ _)).mpr <| Filter.Eventually.of_forall
        fun x hx => Set.mem_image_of_mem _ (hD hx)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn H.continuous.continuousOn
    exact Integrable.of_bound hmeas M
      ((ae_restrict_iff' (measurableSet_patternAdeleDomain K _ _)).mpr <| Filter.Eventually.of_forall
        fun x hx => hM x (hD hx))
  refine ⟨∫ x, H x ∂ν, ?_, ?_⟩
  · rw [ContinuousMap.integral_apply hI,
      borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK hφ μ hμ]
    change (∫ x : X, φ (l x.val * g * (1 : E)) * χ x ∂ν) = _
    simp only [mul_one]
    rfl
  · intro a hA
    symm
    rw [← weightCLM_apply, ← (weightCLM m a).integral_comp_comm hI,
      borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK hA μ hμ]
    apply integral_congr_ae
    filter_upwards with x
    rw [weightCLM_apply]
    change (∫ b : B, a b * (φ (l x.val * g * b) * χ x) ∂m) =
      (∫ b : B, a b * φ (l x.val * g * b) ∂m) * χ x
    simp_rw [← mul_assoc, integral_mul_const]

end Test

open Filter Langlands.Global.RankinSelbergGlobal Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

universe w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Y" => Matrix.unitaryGroup (Fin r) ℂ
local notation "η" => ComplexGodement.compactMatrixHaar r
private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

/-- A map on sections commutes with weighted averages on compact subgroups
lying over the standard compact. -/
def KPCompactAverageCompatibility (S : Submodule ℂ (E → ℂ)) (T : (E → ℂ) → E → ℂ) : Prop :=
  ∀ (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (m : Measure B) [IsFiniteMeasure m], (∀ b : B, p b ∈ standardCompact K r) →
    ∀ f ∈ S, ∀ a : C(B, ℂ), coverRightCompactKernelAverage B m a f ∈ S ∧
      T (coverRightCompactKernelAverage B m a f) = coverRightCompactKernelAverage B m a (T f)

variable
  [Finite A] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
/-- Commutation with compact averages implies unitary average evaluation for the
Whittaker functional on the image of the section space. -/
theorem KPCompactAverageCompatibility.whittaker
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    {S : Submodule ℂ (E → ℂ)} {T : (E → ℂ) → E → ℂ}
    (hT : ∀ f ∈ S, T f ∈ continuousRationalInvariantFunctions σ)
    (h : KPCompactAverageCompatibility D S T) :
    KPUnitaryAverageEvaluation j S (fun f => borelWhittakerCoefficient
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ (T f) 1) := by
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let := D.adelic_isTopologicalGroup hOpen
  have : T2Space E := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  intro f hf v
  let ρ : Y →* E := (D.localEmbedding (.inr v)).comp ((j v).comp Unitary.toUnits)
  have hρ : Continuous ρ := (D.continuous_localEmbedding hOpen (.inr v)).comp
    ((hj v).1.comp continuous_unitary_toUnits)
  have hρi : Function.Injective ρ := by
    intro x y he
    have he' := D.localEmbedding_injective (.inr v) (show D.localEmbedding (.inr v)
      (j v (Unitary.toUnits x)) = D.localEmbedding (.inr v) (j v (Unitary.toUnits y)) from he)
    have he'' := congrArg (fun z => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) z)) he'
    simp only [(hj v).2] at he''
    exact Subtype.ext (congrArg Units.val he'')
  let B := ρ.range
  have hec : Continuous (Equiv.ofInjective ρ hρi) := hρ.subtype_mk _
  let e : Y ≃ₜ B := hec.homeoOfEquivCompactToT2
  have he1 : e 1 = 1 := Subtype.ext (map_one ρ)
  let : CompactSpace B := e.compactSpace
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  let m := Measure.map e.toMeasurableEquiv η
  have hB (b : B) : p b ∈ standardCompact K r := by
    obtain ⟨x, rfl⟩ := e.surjective b
    change p (D.localEmbedding (.inr v) (j v (Unitary.toUnits x))) ∈ standardCompact K r
    rw [projection_localEmbedding_kpComplexSplitting (j := j) (fun q => (hj q).2)]
    exact ArchimedeanPlaceModel.inclusion_mem_standardCompact _ (toUnits_mem_unitaryCompact x)
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  have hlc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hcompat : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  obtain ⟨u, hu, hu'⟩ := exists_borelWhittakerCoefficient_compact_test U L.val hlc hcompat hlrat
    ψ hψ hψK B m (hT f hf) 1
  refine ⟨⟨fun y => u (e y), u.continuous.comp e.continuous⟩, ?_, ?_⟩
  · exact (congrArg u he1).trans hu
  intro w
  let a : C(B, ℂ) := ⟨fun b => w (e.symm b), w.continuous.comp e.symm.continuous⟩
  have hmap (q : B → ℂ) : (∫ b, a b * q b ∂m) = ∫ y, w y * q (e y) ∂η := by
    refine (integral_map_equiv e.toMeasurableEquiv (fun b => a b * q b)).trans ?_
    apply integral_congr_ae
    filter_upwards with y
    change w (e.symm (e y)) * q (e y) = _
    rw [e.symm_apply_apply]
  have heq : coverRightCompactKernelAverage B m a f = kpUnitaryPlaceAverage j v w f := by
    funext g
    exact hmap (fun b => f (g * b))
  obtain ⟨hmem, hcomm⟩ := h B m hB f hf a
  rw [← heq]
  refine ⟨hmem, ?_⟩
  dsimp only
  rw [hcomm]
  exact (hu' a (hcomm ▸ hT _ hmem)).trans (hmap u)

open _root_.AlgebraicGeometry _root_.CategoryTheory Langlands.Analysis.Meromorphic
open Langlands.GroupScheme.GeneralLinear
open scoped Manifold _root_.Topology _root_.CategoryTheory.MonObj

variable (c : ℤ) {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

set_option hygiene false in
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
set_option hygiene false in
local notation "W" => borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ

set_option maxHeartbeats 1500000 in
/-- The regular and exceptional Whittaker functionals both admit continuous unitary tests.
For the exceptional functional, continuity of the residue in the group variable is assumed. -/
theorem kpWhittakerUnitaryAverageEvaluation
    (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (hr : 0 < r) (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) :
    (∀ ν ∈ U, KPUnitaryAverageEvaluation j 𝒮 (fun f => W (Eis ν f) 1)) ∧
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ) →
      ∀ θ : (E → ℂ) → E → ℂ, IsKPExceptionalResidue D 𝒮 Λ Eis U θ →
        (∀ f ∈ 𝒮, Continuous (θ f)) → KPUnitaryAverageEvaluation j 𝒮 (fun f => W (θ f) 1) := by
  have hsmooth := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  let : Smooth (kpLinearScheme K r).X.hom := hsmooth.smooth
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hstd : GroupScheme.IsClosedSubgroup
      (GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)) := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  constructor
  · intro ν hν
    apply KPCompactAverageCompatibility.whittaker D hOpen hπ hA σ hσ hj ψ hψ hψK
    · intro f hf
      exact ⟨kpContinuedEisensteinContinuity D c hOpen hπ hA σ hσ hr hω hl Eis U hdom hmer ν hν f hf,
        kpEisensteinContinuation_rationalInvariant D c hOpen hπ hA σ hσ ω l Eis U hdom hmer hf hν⟩
    intro B _ _ _ m _ hB f hf a
    obtain ⟨hmem, hcomm, _⟩ := kpCompactAverageEisensteinEvaluation D c hOpen hπ hA σ hσ B m
      hr hstd hsmooth hcalc hB hω hl Eis U hdom hmer f hf a
    exact ⟨hmem, funext (fun g => hcomm g ν hν)⟩
  · intro Λ hΛ θ hθ hcont
    apply KPCompactAverageCompatibility.whittaker D hOpen hπ hA σ hσ hj ψ hψ hψK
    · intro f hf
      exact ⟨hcont f hf, kpExceptionalResidueRationalInvariance D c hOpen hπ hA σ hσ ω l Eis U Λ
        hdom hmer (neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmer f hf 1).2.1) θ hθ f hf⟩
    intro B _ _ _ m _ hB f hf a
    obtain ⟨hmem, _, hcomm⟩ := kpExceptionalResidueCompactAverage D c hOpen hπ hA σ hσ B m
      hr hstd hsmooth hcalc hB hω hl Eis U hdom hmer Λ hΛ θ hθ f hf a
    exact ⟨hmem, hcomm⟩

end Langlands.KazhdanPatterson

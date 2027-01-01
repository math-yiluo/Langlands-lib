import Langlands.Stabilization.Local.WeightedPadic.CompactAdjunctionProof
import Langlands.Stabilization.Local.WeightedPadic.ReturnScalar

/-! # Passing the two Hermitian estimates through an inducing intertwiner -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel.StandardIntertwining
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.UnramifiedOperatorFamily

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u v

open private compactMap map_cross from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective
open private map_numerator from Langlands.Stabilization.Local.WeightedPadic.ReturnScalar
open Filter

/-- It suffices to know adjunction and a lower bound on a dense subset, provided
both evaluated images are continuous at the parameter of interest. -/
theorem tests_at {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (v : V) (w : W) (k : ℂ) (C : ℝ) (J : X → W) (O : X → V) {x : X}
    (hj : ContinuousAt J x) (ho : ContinuousAt O x) {U : Set X} (hd : Dense U)
    (h : ∀ z ∈ U, inner ℂ (O z) v = k * inner ℂ w (J z) ∧ ‖v‖ ≤ C * ‖J z‖) :
    inner ℂ (O x) v = k * inner ℂ w (J x) ∧ ‖v‖ ≤ C * ‖J x‖ := by
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  refine ⟨tendsto_nhds_unique_of_eventuallyEq
    (ho.continuousWithinAt.inner (continuousWithinAt_const (s := U) (b := v)))
    ((continuousWithinAt_const (s := U) (b := k)).mul ((continuousWithinAt_const (s := U) (b := w)).inner
      hj.continuousWithinAt)) ?_,ge_of_tendsto
    ((continuousWithinAt_const (s := U) (b := C)).mul hj.continuousWithinAt.norm) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz).1
  · filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz).2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (A : SmoothRep.{0,u,v} ℂ (levi χ))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : rationalPoints G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : parabolic ψ', ∃ k : K, g = p.val * k.val)
  (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)

local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
local notation "d₀" => commonDecomposition χ ψ hψ
local notation "d₁" => commonDecomposition χ ψ' hψ'
local notation "U₀" => radical_isClosed ψ
local notation "U₁" => radical_isClosed ψ'


variable {B : SmoothRep.{0,u,v} ℂ (levi χ)}
  (q : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K B)
  (T : A.representation.IntertwiningMap B.representation)

local notation "T₀" => compactMap χ A K ψ hψ T
local notation "T₁" => compactMap χ A K ψ' hψ' T
local notation "Xχ" => unramifiedCharacters (normCharacters χ)
variable (p' : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A)
  (q' : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK B)

set_option maxHeartbeats 5500000 in
/-- Uniform inverse bound and constant adjunction in the seminorms from one
irreducible inducing representation, at every common regular unitary point. -/
theorem projected_estimates (he : q.region = p.region) (he' : q'.region = p'.region)
    (hi : B.IsIrreducible) (ha : B.IsAdmissible) (b : InvariantPositiveForm B.representation) :
    let M := compactNormModel χ hG B K hK ψ hψ hψK b
    let N := compactNormModel χ hG B K hK ψ' hψ' hψ'K b
    ∃ (k : ℂ) (C : ℝ), k ≠ 0 ∧ ∀ (z : Xu) (hz : unitaryParameter χ z ∈ p.regularRegion)
      (hz' : unitaryParameter χ z ∈ p'.regularRegion)
      (f : CompactInductionPicture d₀ K A) (g : CompactInductionPicture d₁ K A),
      inner ℂ (M (T₀ (p'.presentation.continuedOperator ⟨unitaryParameter χ z,hz'⟩ g))) (M (T₀ f)) =
        k * inner ℂ (N (T₁ g)) (N (T₁ (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩ f))) ∧
      ‖M (T₀ f)‖ ≤ C * ‖N (T₁ (p.presentation.continuedOperator ⟨unitaryParameter χ z,hz⟩ f))‖ := by
  intro M N
  obtain ⟨k,hk,a,h₁,hk'⟩ := compactAdjunction χ hG B hi ha K hK ψ hψ hψK ψ' hψ' hψ'K q q' b
  obtain ⟨a',C,h₂,hC⟩ := irreducible_bound χ hG B K hK ψ hψ hψK ψ' hψ' hψ'K q hi ha b
  let := rationalUnramifiedRegularFunctions_isDomain (parameterScheme χ)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG)
  refine ⟨k,C,hk,fun z hz hz' f g => ?_⟩
  let J (y : Xu) := (p.presentation.denominator.val (unitaryParameter χ y))⁻¹ •
    N (T₁ (p.presentation.numerator (unitaryParameter χ y) f))
  let O (y : Xu) := (p'.presentation.denominator.val (unitaryParameter χ y))⁻¹ •
    M (T₀ (p'.presentation.numerator (unitaryParameter χ y) g))
  have hunit : Continuous (unitaryParameter χ) := continuous_induced_rng.2 continuous_subtype_val
  have hj : ContinuousAt J z := by
    apply (((continuous_unramifiedRegularFunction _ p.presentation.denominator).comp hunit).continuousAt.inv₀ hz).smul
    exact ((continuous_of_polynomial_univ (fun w : Xχ => N (T₁ (p.presentation.numerator w f)))
      (((p.presentation.polynomial f).linearMap T₁).linearMap N.toLinearMap)).comp hunit).continuousAt
  have ho : ContinuousAt O z := by
    apply (((continuous_unramifiedRegularFunction _ p'.presentation.denominator).comp hunit).continuousAt.inv₀ hz').smul
    exact ((continuous_of_polynomial_univ (fun w : Xχ => M (T₀ (p'.presentation.numerator w g)))
      (((p'.presentation.polynomial g).linearMap T₀).linearMap M.toLinearMap)).comp hunit).continuousAt
  have hd := dense_unitary_regular_nonzero χ hG
    (a * a' * (p.presentation.denominator * p'.presentation.denominator))
    (mul_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero (p.presentation.denominator_ne_zero p.nonempty_region)
      (p'.presentation.denominator_ne_zero p'.nonempty_region)))
  have hest : inner ℂ (O z) (M (T₀ f)) = k * inner ℂ (N (T₁ g)) (J z) ∧
      ‖M (T₀ f)‖ ≤ C * ‖J z‖ := by
    refine tests_at _ _ _ _ J O hj ho hd ?_
    intro y hy
    let w := unitaryParameter χ y
    change (a.val w * a'.val w) * (p.presentation.denominator.val w * p'.presentation.denominator.val w) ≠ 0 at hy
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨hq,hq',h⟩ := hk' y (mul_ne_zero_iff.mp hl).1
    obtain ⟨_,hb⟩ := hC y (mul_ne_zero_iff.mp hl).2
    have hj' : J y = N (q.presentation.continuedOperator ⟨w,hq⟩ (T₀ f)) := by
      dsimp only [J]
      rw [map_numerator χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T he w hq,
        N.map_smul,inv_smul_smul₀ (mul_ne_zero_iff.mp hr).1]
    have ho' : O y = M (q'.presentation.continuedOperator ⟨w,hq'⟩ (T₁ g)) := by
      dsimp only [O]
      rw [map_numerator χ hG A K hK ψ' hψ' hψ'K ψ hψ hψK p' q' T he' w hq',
        M.map_smul,inv_smul_smul₀ (mul_ne_zero_iff.mp hr).2]
    rw [ho',hj']
    refine ⟨?_,hb (T₀ f)⟩
    dsimp only [M,N]
    rw [compactNormModel_inner,compactNormModel_inner]
    exact h _ _
  simpa only [RationalOperatorContinuationData.continuedOperator, LinearMap.smul_apply,
    map_smul,J,O] using hest

end Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return

import Langlands.Covering.KazhdanPatterson.KPTraceCoverCuspidal
import Langlands.Covering.KazhdanPatterson.KPTraceCoverHaar
import Langlands.Covering.CentralCoverConvolutionPowers
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Trace class for products of smooth kernels on the automorphic cover -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped CategoryTheory.MonObj NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

private theorem integral_convolution_zero {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (dg : Measure E) [dg.IsHaarMeasure]
    {N : Type u} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (j : N →* E) (hj : IsClosedEmbedding j) (dn : Measure N) [dn.IsHaarMeasure]
    {f g : E → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (hz : ∀ a b : E, ∫ n : N, g (a * j n * b) ∂dn = 0) (a b : E) :
    ∫ n : N, convolutionIntegral dg f g (a * j n * b) ∂dn = 0 := by
  let := hj.locallyCompactSpace
  let d : E ≃ₜ E := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight b)
  have hd : IsClosedEmbedding (fun n : N => a * j n * b) := d.isClosedEmbedding.comp hj
  let K (n : N) (t : E) := f t * g (t⁻¹ * (a * j n * b))
  have hi : Integrable (Function.uncurry K) (dn.prod dg) := by
    have hc : Continuous (Function.uncurry K) := (hf.comp continuous_snd).mul
      (hg.comp (continuous_snd.inv.mul (hd.continuous.comp continuous_fst)))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((hd.isCompact_preimage (hf'.mul hg')).prod hf')
    rintro ⟨n,t⟩ h
    by_contra hn
    obtain ⟨ht,hu⟩ := mul_ne_zero_iff.mp hn
    exact h ⟨⟨t, subset_tsupport _ ht, _, subset_tsupport _ hu, mul_inv_cancel_left _ _⟩,
      subset_tsupport _ ht⟩
  change ∫ n, ∫ t, K n t ∂dg ∂dn = 0
  rw [integral_integral_swap hi]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun t => by
    simp only [K, ← mul_assoc, integral_const_mul, hz, mul_zero, Pi.zero_apply]

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {j : CoverStandardRadicalLifts P π σ}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The translated radical condition on the second factor suffices. -/
theorem HasZeroRadicalIntegrals.convolution {f g : E → ℂ}
    (hz : j.HasZeroRadicalIntegrals g) (hf : IsCoverTestFunction π f)
    (hg : IsCoverTestFunction π g) :
    j.HasZeroRadicalIntegrals (convolutionIntegral (coverHaarMeasure hπ) f g) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  intro J hJ dn hdn
  exact integral_convolution_zero _ (j.lift J) (j.isClosedEmbedding_lift hπ J) dn
    hf.1.1 hf.2.1 hg.1.1 hg.2.1 (hz J hJ dn hdn)

/-- The span of convolution products of smooth cover tests with vanishing
translated radical integrals on the second factor. -/
def cuspidalProductSpan (lifts : CoverStandardRadicalLifts P π σ) : Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ {k | ∃ f g : E → ℂ, IsCoverTestFunction π f ∧ IsCoverTestFunction π g ∧
    lifts.HasZeroRadicalIntegrals g ∧ k = convolutionIntegral (coverHaarMeasure hπ) f g}

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts

namespace Langlands.KazhdanPatterson

private theorem traceClass_of_closed_inputs {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H)
    (hB : IsHilbertSchmidt B) (S : Set H) (hS : IsClosed S) (hBS : ∀ u, B u ∈ S)
    (hA : ∀ T : H →L[ℂ] H, (∀ u, ∃ v ∈ S, T u = A v) → IsHilbertSchmidt T) :
    IsTraceClass (A.comp B) := by
  let W := (LinearMap.range B.toLinearMap).topologicalClosure
  let : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hw : (W : Set H) ⊆ S := closure_minimal (by rintro _ ⟨u, rfl⟩; exact hBS u) hS
  have ht := hA (A.comp W.starProjection) fun u =>
    ⟨_, hw (W.starProjection_apply_mem u), rfl⟩
  have he : A.comp B = (A.comp W.starProjection).comp B := by
    ext1 u
    have hu : B u ∈ W := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hu]
  rw [he]
  exact hilbertSchmidtProductTraceClass _ _ _ _ hB ht

private theorem traceClass_of_span {G : Type u} [Group G] [MeasurableSpace G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dg : Measure G) (π : G →* (H →L[ℂ] H)) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun a => π a x) dg) (S : Set (G → ℂ))
    (hS : ∀ k ∈ S, ∃ hi : Integrable k dg, IsTraceClass (integratedIsometricAction dg π hn hm k hi))
    (k : G → ℂ) (hk : k ∈ Submodule.span ℂ S) :
    ∃ hi : Integrable k dg, IsTraceClass (integratedIsometricAction dg π hn hm k hi) := by
  induction hk using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    convert (isTraceClass_zero (E := H)) using 1
    ext1 x
    simp [integratedIsometricAction_apply]
  | add f g _ _ hf hg =>
    obtain ⟨hi, ht⟩ := hf
    obtain ⟨hj, hu⟩ := hg
    refine ⟨hi.add hj, ?_⟩
    convert isTraceClass_add _ _ ht hu using 1
    ext1 x
    simp only [integratedIsometricAction_apply, Pi.add_apply, add_smul, _root_.add_apply]
    exact integral_add (isometricActionIntegrand_integrable dg π hn hm f hi x)
      (isometricActionIntegrand_integrable dg π hn hm g hj x)
  | smul c f _ hf =>
    obtain ⟨hi, ht⟩ := hf
    refine ⟨hi.smul c, ?_⟩
    convert isTraceClass_smul c _ ht using 1
    ext1 x
    simp only [integratedIsometricAction_apply, Pi.smul_apply, smul_assoc,
      _root_.smul_apply, integral_smul]

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "E" => D.cocycle.Extension
variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "V" => Lp ℂ 2 ν
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors RepresentationGrowth
include hOpen hπ hσ hν in
/-- On the automorphic quotient, the integrated action of any finite linear
combination of smooth convolutions with the radical condition on the right
factor is trace class for a suitable family of standard lifts. -/
theorem exists_kpTraceCoverProduct_traceClass (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∃ (P : StandardParabolicFamily K (kpLinearScheme K r))
      (lifts : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
      ∀ k ∈ lifts.cuspidalProductSpan cov, ∀ T : V →L[ℂ] V,
        (∀ v, T v = kpTraceCoverIntegral D hOpen hπ σ hν k v) → IsTraceClass T := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  letI := isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  obtain ⟨hΔ, hcent⟩ := kpTrace_automorphic_topology D hOpen hπ σ hσ hr hA
  letI : LocallyCompactSpace Δ := hΔ.locallyCompactSpace
  letI : SecondCountableTopology Δ := TopologicalSpace.Subtype.secondCountableTopology (Δ : Set E)
  obtain ⟨vol, hvol, hright, hcompat⟩ := kpTrace_compatible_of_open_center Δ hΔ hcent
    (coverHaarMeasure cov) ν hne hν
  let hs := (isConnectedReductive_generalLinear K (Fin r)).smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hs
  letI := leftQuotient_t2Space Δ hΔ
  letI := hcompat.regular
  letI := kpTrace_openPosMeasure D hOpen hπ σ hν hne
  have hσΔ : (kpCoverRationalLift D σ).range ≤ Δ := by
    rw [range_kpCoverRationalLift]
    exact le_sup_right
  obtain ⟨P, j, hHS⟩ := exists_kpTraceCoverIntegral_hilbertSchmidt (H := V) D hOpen hπ σ hσ hν hr hA hne
  refine ⟨P, j, fun k hk T hT => ?_⟩
  let dg := coverHaarMeasure cov
  let R := quotientRightRegular Δ ν hcompat.right_invariant
  have hn := norm_quotientRightRegular_apply Δ ν hcompat.right_invariant
  have hm := aestronglyMeasurable_quotientRightRegular_apply Δ ν hcompat.right_invariant dg
  suffices hi : ∃ h : Integrable k dg, IsTraceClass (integratedIsometricAction dg R hn hm k h) by
    obtain ⟨h, ht⟩ := hi
    have he : T = integratedIsometricAction dg R hn hm k h := ContinuousLinearMap.ext hT
    rwa [he]
  refine traceClass_of_span dg R hn hm _ ?_ k hk
  rintro _ ⟨f, g, hf, hg, hz, rfl⟩
  have hi : Integrable f dg := hf.1.1.integrable_of_hasCompactSupport hf.2.1
  have hj : Integrable g dg := hg.1.1.integrable_of_hasCompactSupport hg.2.1
  obtain ⟨hint, heq⟩ := integratedActionConvolution E V dg R hn hm f g hi hj
  refine ⟨hint, ?_⟩
  unfold convolutionIntegral
  rw [heq]
  let B := integratedIsometricAction dg R hn hm g hj
  have hB : IsHilbertSchmidt B := hHS g hg B fun v =>
    ⟨v, rfl, j.isCuspidalAlong_smoothing cov Δ hΔ hσΔ vol hcompat hg hz v⟩
  refine traceClass_of_closed_inputs _ B hB _
    (j.isClosed_isCuspidalAlong_smoothing cov Δ hΔ hσΔ vol hcompat hf) ?_ ?_
  · intro v
    let c := convolutionIntegral dg f g
    have hc : IsCoverTestFunction (kpCoverProjection D) c :=
      isCoverTestFunction_convolutionIntegral cov hs hc hf hg
    have he : quotientCoverSmoothing cov Δ f (B v) = quotientCoverSmoothing cov Δ c v := by
      funext x
      let a : C_c(E, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
      let b : C_c(E, ℂ) := ⟨⟨c, hc.1.1⟩, hc.2.1⟩
      exact quotientConvolution_congr dg Δ hΔ vol hcompat a b (B v) v
        (congrArg (fun T : V →L[ℂ] V => T v) heq.symm) x
    change j.IsCuspidalAlong P.top (quotientCoverSmoothing cov Δ f (B v))
    rw [he]
    exact j.isCuspidalAlong_smoothing cov Δ hΔ hσΔ vol hcompat hc (hz.convolution cov hf hg) v
  · intro U hU
    refine hHS f hf U fun u => ?_
    obtain ⟨v, hv, he⟩ := hU u
    exact ⟨v, he, hv⟩

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPTraceCoverMass
import Langlands.Covering.CentralCoverRightConvolutionDifferentiation
import Langlands.Analysis.Local.QuotientConvolutionKernelProof
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof

/-! # Growth of smooth convolutions on quotients of central covers -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u v z
open MeasureTheory Filter
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Analysis
open Langlands.KazhdanPatterson
open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise CompactlySupported InnerProductSpace
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Covering.CentralCover
open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
  Langlands.LinearAlgebra.RationalSpan Langlands.Analysis.OperatorIdeals
open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors
  RepresentationGrowth WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

variable (Δ : Subgroup E) (hΔ : IsClosed (Δ : Set E))
  [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
  [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasure ν]
  (hν : IsCompatible Δ (coverHaarMeasure hπ) vol ν)

local notation "dg" => coverHaarMeasure hπ
local notation "q" => LeftCosetSpace.mk Δ
local notation "V" => Lp ℂ 2 ν

/-- The pointwise representative of right convolution of a quotient vector. -/
def quotientCoverSmoothing (k : E → ℂ) (v : V) : E → ℂ :=
  coverRightConvolution hπ k (v ∘ q)

include hΔ hν in
private theorem pullback_locallyIntegrable (v : V) : LocallyIntegrable (v ∘ q) dg := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  apply locallyIntegrable_iff.mpr
  intro S hS
  obtain ⟨b, hbS, _, hbComp, _⟩ :=
    exists_continuous_one_zero_of_isCompact hS isClosed_empty (disjoint_empty S)
  let k : C_c(E, ℂ) := ⟨⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩,
    hbComp.comp_left Complex.ofReal_zero⟩
  obtain ⟨_, _, hint, _⟩ := quotientConvolutionKernel Δ hΔ vol dg ν hν k
  apply ((hint 1 v).1).integrableOn.congr
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
  have hb : b x = 1 := hbS hx
  change (b x : ℂ) * v (q (1 * x)) = v (q x)
  simp only [hb, Complex.ofReal_one, one_mul]

include hΔ hν in
/-- The subgroup mass bound gives a common height degree for all test kernels. -/
theorem quotientCoverSmoothing_growth (H : E → ℝ) (hH : ∀ x, 1 ≤ H x)
    (hm : kpTraceMassBound Δ vol H) :
    ∃ m : ℕ, ∀ k : E → ℂ, IsCoverTestFunction π k → ∀ v : V,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖quotientCoverSmoothing hπ Δ k v x‖ ≤ B * H x ^ m := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  obtain ⟨m, hMass⟩ := hm
  refine ⟨m, fun k hk v => ?_⟩
  let f : C_c(E, ℂ) := ⟨⟨k, hk.1.1⟩, hk.2.1⟩
  obtain ⟨w, _, hPair, hPairBound⟩ := quotientConvolutionKernel Δ hΔ vol dg ν hν f
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  let L := B * ∫ a, ‖f a‖ ∂dg
  have hL : 0 ≤ L := mul_nonneg hB₀ (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨C, hC, hBound⟩ := hMass (tsupport f * (tsupport f)⁻¹)
    (f.hasCompactSupport.mul f.hasCompactSupport.inv)
  refine ⟨Real.sqrt (L * C) * ‖v‖, by positivity, fun x => ?_⟩
  have he : inner ℂ (w x) v = quotientCoverSmoothing hπ Δ k v x := (hPair x v).2
  rw [← he, mul_right_comm]
  have hHpow : 1 ≤ H x ^ m := one_le_pow₀ (hH x)
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hC), mul_assoc]
  calc
    ‖w x‖ ^ 2 ≤ L * vol.real (Subtype.val ⁻¹' ((fun t => x * t * x⁻¹) ''
        (tsupport f * (tsupport f)⁻¹))) := hPairBound x B hB
    _ ≤ L * (C * H x ^ m) := mul_le_mul_of_nonneg_left (hBound x) hL
    _ ≤ L * (C * (H x ^ m) ^ 2) := by gcongr; exact le_self_pow₀ hHpow (by decide)

variable [IsAffineHom G.X.hom] {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) (ρ : MatrixRepresentation G (Fin N))
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ)
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

include hΔ hν in
/-- When the pointwise convolutions are cuspidal, the integrated operator
has smooth cuspidal image with uniform growth across derivatives. -/
theorem hasSmoothCuspidalImage_convolution (hN : 0 < N)
    (hm : kpTraceMassBound Δ vol (adelicHeight F G ρ ∘ π))
    (k : E → ℂ) (hk : IsCoverTestFunction π k) (T : H →L[ℂ] V)
    (ht : ∀ u, ∃ v : V,
      T u = ∫ g, k g • quotientRightRegular Δ ν hν.right_invariant g v ∂dg ∧
      lifts.IsCuspidalAlong P.top (quotientCoverSmoothing hπ Δ k v)) :
    HasSmoothCuspidalImage hs hc ρ P lifts q T := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  let := leftQuotient_t2Space Δ hΔ
  let := leftQuotient_locallyCompactSpace Δ
  let := hν.regular
  obtain ⟨m, hg⟩ := quotientCoverSmoothing_growth hπ Δ hΔ vol hν _
    (fun x => one_le_adelicHeight F G ρ hN (π x)) hm
  intro u
  obtain ⟨v, hv, hcus⟩ := ht u
  obtain ⟨_, hsm, hd⟩ := coverRightConvolutionDifferentiation d hs hc hπ hk
    (pullback_locallyIntegrable hπ Δ hΔ vol hν v)
  let f := quotientCoverSmoothing hπ Δ k v
  have hinv (a : Δ) (x : E) : f (a.val * x) = f x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun b => by
      simp only [Function.comp_apply, mul_assoc, LeftCosetSpace.mk_subgroup_mul]
  refine ⟨LeftCosetSpace.lift Δ f hinv, LeftCosetSpace.continuous_lift Δ f hinv hsm.1,
    ?_, hsm, hcus, (m : ℝ), by positivity, fun s => ?_⟩
  · rw [hv]
    let act (x : LeftQuotient Δ) (a : E) := rightTranslate Δ a x
    have hact : Continuous (fun z : LeftQuotient Δ × E => act z.1 z.2) :=
      (continuous_rightTranslate_uncurry Δ).comp continuous_swap
    have hi : Integrable k dg := hk.1.1.integrable_of_hasCompactSupport hk.2.1
    have hh := integratedTranslationPointwise _ ν E dg act hact.measurable hν.right_invariant
      (quotientRightRegular Δ ν hν.right_invariant)
      (norm_quotientRightRegular_apply Δ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Δ ν hν.right_invariant dg)
      (quotientRightRegular_coeFn Δ ν hν.right_invariant) k hi v
    exact hh.2.trans (Eventually.of_forall fun a => by
      obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Δ a
      rfl)
  · let D := adelicDirectionalWordEnveloping hs s
    obtain ⟨B, hB, hbound⟩ := hg _
      (coverConvolutionKernelDerivative_testFunction d hs hc hπ hk D).1 v
    refine ⟨B, hB, fun x => ?_⟩
    change ‖coverEnvelopingValue hc hsm D x‖ ≤ _
    rw [hd, Real.rpow_natCast]
    exact hbound x

end Langlands.Covering.CentralCover

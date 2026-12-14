import Langlands.Covering.KazhdanPatterson.KPTraceCoverPeriod
import Langlands.Covering.KazhdanPatterson.KPTraceCoverGrowth

/-! # Cuspidal smoothing on finite central covers -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v
open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Topology
open scoped CategoryTheory.MonObj ENNReal CompactlySupported
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open AdelicGroupPoints AdelicSubgroupPoints StandardConstantTerm StandardParabolicFamily

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts P π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "Idx" => StandardIndex F G P.i P.ν
local notation "U[" J "]" => standardUnipotent P.i P.ν (Subtype.val J)
local notation "N[" J "]" => adelicPoints F G U[J]
local notation "Γ[" J "]" => AdelicSubgroupPoints.rationalSubgroup F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "closed[" J "]" => isClosed_adelicPoints_standardUnipotent F G P.i P.ν (Subtype.val J)

/-- The integral of each two-sided translate of `k` over each proper lifted
standard unipotent radical is zero. -/
def HasZeroRadicalIntegrals (k : E → ℂ) : Prop :=
  ∀ J : Idx, J < P.top → ∀ dn : Measure N[J], dn.IsHaarMeasure →
    ∀ a b : E, ∫ n : N[J], k (a * j.lift J n * b) ∂dn = 0

include hπ in
omit [IsTopologicalGroup E] in
theorem isClosedEmbedding_lift (J : Idx) : IsClosedEmbedding (j.lift J) := by
  let := hπ.t2Space
  have hcomp : IsClosedEmbedding (π ∘ j.lift J) := by
    rw [show (π ∘ j.lift J) = Subtype.val from funext (j.isLift J).lift]
    exact (closed[J]).isClosedEmbedding_subtypeVal
  have hj := (j.isLift J).continuous
  have hc := hπ.isCoveringMap.continuous
  exact .of_isEmbedding_isClosedMap (.of_comp hj hc hcomp.isEmbedding)
    (isProperMap_of_comp_of_t2 hj hc hcomp.isProperMap).isClosedMap

variable (Δ : Subgroup E) (hΔ : IsClosed (Δ : Set E)) (hσ : σ.range ≤ Δ)
  [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
  [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasure ν]
  (hν : IsCompatible Δ (coverHaarMeasure hπ) vol ν)
  {k : E → ℂ} (hk : IsCoverTestFunction π k)

include hσ in
omit [IsTopologicalGroup E] [MeasurableSpace Δ] [BorelSpace Δ]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)] in
private theorem lift_mem (J : Idx) (δ : Γ[J]) : j.lift J δ ∈ Δ := by
  have hδ : δ.val.val ∈ AdelicGroupPoints.rationalSubgroup F G := by
    obtain ⟨r, hr⟩ := δ.2
    exact ⟨r.val, congrArg Subtype.val hr⟩
  exact hσ ⟨_, ((j.isLift J).rational δ.val hδ).symm⟩

include hΔ hσ hν hk in
/-- Pointwise cuspidality after smoothing cuts out a closed set of input vectors. -/
theorem isClosed_isCuspidalAlong_smoothing :
    IsClosed {v : Lp ℂ 2 ν | j.IsCuspidalAlong P.top (quotientCoverSmoothing hπ Δ k v)} := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  let f : C_c(E, ℂ) := ⟨⟨k, hk.1.1⟩, hk.2.1⟩
  simp only [IsCuspidalAlong, funext_iff, Pi.zero_apply, ofPred_forall]
  refine isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun x => ?_
  let : IsClosed (N[J] : Set (AdelicGroupPoints F G)) := closed[J]
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G P.i P.ν
    P.connectedReductive P.maximalSplit P.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let τ := normalizedRationalQuotientHaarMeasure F G U[J]
  let : IsProbabilityMeasure τ := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  exact isClosed_eq (continuous_quotientConvolutionPeriod (coverHaarMeasure hπ) Δ hΔ vol hν
    (j.lift J) Γ[J] (j.lift_mem Δ hσ J) f (j.isLift J).continuous τ x) continuous_const

include hΔ hσ hν hk in
/-- Smoothing with a test whose translated radical integrals vanish produces
pointwise cuspidal functions for all input vectors. -/
theorem isCuspidalAlong_smoothing (hz : j.HasZeroRadicalIntegrals k) (v : Lp ℂ 2 ν) :
    j.IsCuspidalAlong P.top (quotientCoverSmoothing hπ Δ k v) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let : PolishSpace E := locallyCompactGroup_polishSpace E
  let := isHaarMeasure_coverHaarMeasure hπ
  let f : C_c(E, ℂ) := ⟨⟨k, hk.1.1⟩, hk.2.1⟩
  intro J hJ
  funext x
  let : IsClosed (N[J] : Set (AdelicGroupPoints F G)) := closed[J]
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G P.i P.ν
    P.connectedReductive P.maximalSplit P.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let dn : Measure N[J] := Measure.haar
  let : dn.IsMulRightInvariant := haar_isMulRightInvariant_of_compactRationalQuotient F G U[J]
  let : dn.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant dn
  have he := quotientConvolutionPeriod_zero (coverHaarMeasure hπ) Δ hΔ vol hν
    (j.lift J) Γ[J] (j.lift_mem Δ hσ J) f (j.isClosedEmbedding_lift hπ J)
    (isDiscrete_rationalSubgroup F G U[J]) dn (hz J hJ dn inferInstance) v x
  unfold constantTerm coverQuotientConstantTerm normalizedRationalQuotientHaarMeasure
  rw [integral_smul_measure]
  exact (congrArg (fun z : ℂ => (quotientMassNormalizer F G U[J]).toReal • z) he).trans
    (smul_zero _)

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts

namespace Langlands.QuotientIntegration
open Langlands.Analysis

/-- Equality in `L²` of two integrated actions implies equality everywhere of
both pointwise convolutions, even for different tests and different inputs. -/
theorem quotientConvolution_congr {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (dg : Measure E) [dg.IsHaarMeasure]
    (Δ : Subgroup E) (hΔ : IsClosed (Δ : Set E))
    [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
    [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (hν : IsCompatible Δ dg vol ν) (f g : C_c(E, ℂ)) (u v : Lp ℂ 2 ν)
    (he : (∫ a, f a • quotientRightRegular Δ ν hν.right_invariant a u ∂dg) =
      ∫ a, g a • quotientRightRegular Δ ν hν.right_invariant a v ∂dg) (x : E) :
    (∫ a, f a * u (leftQuotientMap Δ (x * a)) ∂dg) =
      ∫ a, g a * v (leftQuotientMap Δ (x * a)) ∂dg := by
  let := leftQuotient_t2Space Δ hΔ
  let := leftQuotient_locallyCompactSpace Δ
  let := hν.regular
  let act (y : LeftQuotient Δ) (a : E) := rightTranslate Δ a y
  have hact : Continuous (fun z : LeftQuotient Δ × E => act z.1 z.2) :=
    (continuous_rightTranslate_uncurry Δ).comp continuous_swap
  let S (k : C_c(E, ℂ)) (w : Lp ℂ 2 ν) (y : LeftQuotient Δ) := ∫ a, k a * w (act y a) ∂dg
  have hc (k : C_c(E, ℂ)) (w : Lp ℂ 2 ν) : Continuous (S k w) := by
    obtain ⟨b, hb, hp, -⟩ := quotientConvolutionKernel Δ hΔ vol dg ν hν k
    rw [← (leftQuotient_isOpenQuotientMap Δ).continuous_comp_iff,
      show S k w ∘ leftQuotientMap Δ = fun t => inner ℂ (b t) w from funext fun t => (hp t w).2.symm]
    exact hb.inner continuous_const
  have hae (k : C_c(E, ℂ)) (w : Lp ℂ 2 ν) :
      (⇑(∫ a, k a • quotientRightRegular Δ ν hν.right_invariant a w ∂dg) : LeftQuotient Δ → ℂ)
        =ᵐ[ν] S k w :=
    (integratedTranslationPointwise _ ν E dg act hact.measurable hν.right_invariant
      (quotientRightRegular Δ ν hν.right_invariant)
      (norm_quotientRightRegular_apply Δ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Δ ν hν.right_invariant dg)
      (quotientRightRegular_coeFn Δ ν hν.right_invariant) k
      (k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport) w).2
  have h := hae f u
  rw [he] at h
  exact congrFun (Measure.eq_of_ae_eq (h.symm.trans (hae g v)) (hc f u) (hc g v))
    (leftQuotientMap Δ x)

end Langlands.QuotientIntegration

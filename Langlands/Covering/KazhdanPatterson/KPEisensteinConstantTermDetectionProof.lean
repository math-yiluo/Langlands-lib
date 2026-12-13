import Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction
import Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportDetectionProof
import Langlands.Covering.CentralCoverCompactAverageLineJet
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.KazhdanPatterson.KPCompactAverageCuspidalComponent
import Langlands.Covering.KazhdanPatterson.KPCompactAverageEisensteinEvaluation
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesCuspidalComponentProof

/-!
# Detection by the Borel constant term for Kazhdan–Patterson Eisenstein jets

A finite combination of derivatives along complex lines of a holomorphic regularization of
the continued Kazhdan–Patterson Eisenstein series vanishes pointwise as soon as the same
combination of their Borel constant terms vanishes
(`KPEisensteinConstantTermDetectionStatement`).

The proof detects the non-Borel cuspidal components of each jet by compact averages and
then applies the Borel cuspidal support theorem.

See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

universe u w

/-- Detection by the Borel constant term for the Eisenstein jets, from the vanishing of their
non-Borel cuspidal components. -/
theorem kpEisensteinConstantTermDetection_of_jetCuspidalComponent
    (hJet : KPEisensteinJetCuspidalComponentStatement.{u, w}) :
    KPEisensteinConstantTermDetectionStatement.{u, w} :=
  kpEisensteinConstantTermDetection_of_inputs kpBorelCuspidalSupportDetection hJet

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.MeasureTheory Filter Set TopologicalSpace
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.Analysis.Meromorphic Langlands.FiniteVectors

attribute [local instance] trivialCoefficientAction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem weight_finite_span {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (a : C(B, ℂ)) (ha : a ∈ finiteWeights) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun b : B => fun t => a (b⁻¹ * t))) := by
  let S := orbitSpan leftRegular a
  let : FiniteDimensional ℂ S := (mem_finiteWeights a).mp ha
  let j : C(B, ℂ) →ₗ[ℂ] B → ℂ := ContinuousMap.coeFnLinearMap ℂ
  apply Submodule.finiteDimensional_of_le (S₂ := S.map j)
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact ⟨leftRegular b a, action_mem_orbitSpan _ _ _, rfl⟩

private theorem zeroRank_length (P : BlockShape 0) : P.length = 0 := by
  by_contra h
  have hpos := P.positive ⟨0, Nat.pos_of_ne_zero h⟩
  have hle : P.size ⟨0, Nat.pos_of_ne_zero h⟩ ≤ ∑ i, P.size i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [P.sum_eq] at hle
  omega

private theorem zeroRank_shape (P Q : BlockShape 0) : P = Q := by
  have h1 := zeroRank_length P
  have h2 := zeroRank_length Q
  obtain ⟨lP, sP, pP, hP⟩ := P
  obtain ⟨lQ, sQ, pQ, hQ⟩ := Q
  simp only at h1 h2
  subst h1 h2
  obtain rfl : sP = sQ := funext fun i => i.elim0
  rfl

set_option maxHeartbeats 1500000 in
/-- The non-Borel cuspidal components vanish for all smooth inducing sections. -/
theorem kpEisensteinJetCuspidalComponent : KPEisensteinJetCuspidalComponentStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl Eis U hdom hmer f hf W q G
    hW hq hG heq hsm ν hν e j P hP
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (zeroRank_shape P _) hP
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace D.cocycle.Extension := borel _
  let : BorelSpace D.cocycle.Extension := ⟨rfl⟩
  let p := kpNumberFieldAdelicProjection D
  have hsmooth := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  let : Smooth (kpLinearScheme K r).X.hom := hsmooth.smooth
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hstd : GroupScheme.IsClosedSubgroup
      (GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)) := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  have : T2Space D.cocycle.Extension := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let Kinf := kpArchimedeanCompact K r
  let B := infiniteSubgroupPreimage (kpCoverProjection D) Kinf
  have hB_eq : B = infiniteCompactPreimage p := by
    change infiniteSubgroupPreimage (kpCoverProjection D) (kpArchimedeanCompact K r) = _
    unfold kpArchimedeanCompact
    rw [infiniteSubgroupPreimage_generalLinear, generalLinearMatrixProjection_kpCoverProjection]
    rfl
  have hBc : IsCompact (B : Set D.cocycle.Extension) := by
    rw [hB_eq]
    exact (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
      ((isCompact_standardInfiniteCompact K r).image (AdelicGL.ofInfinite K r).continuous)
  have hB (k : B) : p k ∈ standardCompact K r := by
    have hk : (k : D.cocycle.Extension) ∈ infiniteCompactPreimage p := hB_eq ▸ k.property
    obtain ⟨k', hk', hkk'⟩ := hk
    rw [← hkk']
    change (AdelicGL.ofInfinite K r) k' ∈ standardCompact K r
    apply (mem_standardCompact_iff K r _).mpr
    exact ⟨by rw [AdelicGL.infinite_ofInfinite]; exact hk',
      by rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair]; exact one_mem _⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let m : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure m :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  apply kpCompactAverageCuspidalComponent D hOpen hπ hA σ hσ B m inferInstance inferInstance hr
    (hsm ν hν e j) P
  intro a ha
  let avg := coverRightCompactKernelAverage B m a
  obtain ⟨hfa, hcomm, hbound⟩ := kpCompactAverageEisensteinEvaluation D c hOpen hπ hA σ hσ B m
    hr hstd hsmooth hcalc hB hω hl Eis U
    (fun z hz v hv => hdom z hz v hv _ (isFlatBorelFamily_flatBorelFamily p v)) hmer f hf a
  have hfin : IsInfiniteSubgroupFinite (kpCoverProjection D) Kinf (avg f) :=
    InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage Kinf m a
      (⟨f, hf.1.1⟩ : C(D.cocycle.Extension, ℂ)) (weight_finite_span a ha)
  obtain ⟨hhol, hjet⟩ := compactAverageLineJet B m a hW hG
    (fun z hz y i => (hsm z hz y i).1) (hbound W q G hW hq.continuousOn hG heq)
  have heqa (g) (z) (hz : z ∈ W ∩ U) : q z * Eis z (avg f) g = avg (G z) g := by
    unfold avg
    rw [hcomm g z hz.2]
    simp only [coverRightCompactKernelAverage, ← integral_const_mul, ← heq _ _ hz,
      mul_left_comm (q z)]
  rw [← hjet ν hν e j]
  refine kpEisensteinModerateJetCuspidalComponent kpEisensteinSeriesCuspidalComponent K n r A D c
    hOpen hπ hA σ hσ ε ω l hω hl (fun z => Eis z (avg f)) U (avg f) hfa
    (fun z hz => hdom z hz _ hfa) (hmer _ hfa)
    (kpCoverFrechetContinuationKFiniteReduction.{u,w} coverEisensteinMeromorphicContinuation
      K n r A D c hOpen hπ hA σ hσ ε ω l hω hl Eis U hdom hmer _ hfa hfin)
    W q (fun z => avg (G z)) hW hq hhol heqa ?_ ν hν e j P hP
  intro z hz y i
  unfold avg
  rw [hjet z hz y i]
  exact kpCompactAverage_moderateGrowth D hOpen hπ σ B hr m a (hsm z hz y i)

/-- The Borel constant term detects finite linear combinations of regularized line jets. -/
theorem kpEisensteinConstantTermDetection : KPEisensteinConstantTermDetectionStatement.{u, w} :=
  kpEisensteinConstantTermDetection_of_jetCuspidalComponent kpEisensteinJetCuspidalComponent

end Langlands.KazhdanPatterson

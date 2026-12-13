import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDivisor
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerKFiniteUniformReduction

/-! # Uniform holomorphy and Whittaker continuation for the rank-two arithmetic cover

We specialize the argument of `kpEisensteinUniformHolomorphyKFinite_of_holomorphy`
to a fixed cover, so the scalar input need only hold in rank two.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

open private eq_of_kpContinuations exists_uniformDenominator_of_frechet
  regular_of_uniformDenominator exists_analyticAt_normalizingFraction
  isLocallyUniformHolomorphicAt_of_fraction from
  Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof

namespace KPRankTwoAdelicCoverData

open KPRankTwoGaussExpansion

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  [CompactSpace (AdeleQuotient K)] {ε : rootsOfUnity n K →* ℂˣ}

set_option maxHeartbeats 2600000 in
/-- Upgrade scalar bounds for the rank-two continuation to bounds uniform on compact sets. -/
theorem gaussUniformHolomorphy (hε : Function.Injective ε) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    KPEisensteinUniformHolomorphyKFiniteProperties C.datum 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let D := C.datum
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 C.hc C.ρ C.hJ C.split
    C.split_right C.hcoeff torusQuotientProjection_injective
  have hHol := C.gaussScalarHolomorphy hε
  have hCover : KPCoverEisensteinInstanceStatement.{u} :=
    kpCoverEisensteinInstance_of_cover coverEisensteinTheorem
  let := D.adelicTopology
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D C.isOpen_liftedLevel C.isLocalHomeomorph_projection)
  have hproj : Continuous (kpCoverProjection D) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K 2).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous D C.isOpen_liftedLevel C.isLocalHomeomorph_projection)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin 2)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K 2) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K 2) (Fin 2) := 𝟙 (kpLinearScheme K 2)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K 2).X.left)
    infer_instance
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  obtain ⟨haar, hhaar⟩ := exists_isCovolumeOneAdeleHaar K
  intro ω l hω hl χ hχ Λ hΛ
  dsimp only
  intro Eis U hEis hmer f hf
  obtain ⟨Ψ, hΨcont, hΨFr⟩ :=
    (hCover K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε haar hε hhaar).1
      ρ₁ hN hρ₁ hsmooth hcalc ω l hω hl f hf.1 hf.2
  have hdata (t₀ : Fin 2 → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => Ψ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hΨFr t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM hsmooth hcalc ρ₁ (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hρ₁ R L) (fun t ht g => ?_) ht₀
    exact (Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply hsmooth hcalc
      ρ₁ (kpCoverProjection D) (kpCoverRationalLift D σ) hN hρ₁ R L g (F' t)).trans
        (congrFun (hF'eq t ht).1 g)
  obtain ⟨V, hΨmer⟩ := exists_isMeromorphicOn_of_local hdata
  have hmerf := hmer f hf
  have hUo : IsOpen U := (hmerf 1).1
  have hUd : Dense U := (hmerf 1).2.1
  have hΦc (g : D.cocycle.Extension) : ContinuousOn (fun ν => Eis ν f g) U :=
    ((isMeromorphicOn_iff.mp (hmerf g)).2.2.1).continuousOn
  have heq := eq_of_kpContinuations (fun ν hν F hF => hEis ν hν f hf F hF) hΨcont hmerf hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hmerf
    (hΨmer 1).1 (hΨmer 1).2.1 heq hΨFr
  have hreg (ν₀ : Fin 2 → ℂ) (hν₀ : ν₀ ∈ U) :
      (Continuous (Eis ν₀ f) ∧ IsLeftInvariantUnder (kpCoverRationalLift D σ).range (Eis ν₀ f)) ∧
        IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hUo hUd hν₀ ha hane hΦc hH hbound hprop hnum
  have hΛm : ∀ i j : Fin 2, i < j → MeromorphicOn (Λ i j) univ :=
    fun i j hij => (hΛ i j hij).1
  refine ⟨?_, fun ν₀ hν₀ => (hreg ν₀ hν₀).2, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hc, hi⟩ := (hreg ν hν).1
    rw [range_kpCoverRationalLift] at hi
    exact ⟨hc, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
  · intro ν₀
    obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
    exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩
  · intro ν₀ hdom hT
    let D₁ := {ν : Fin 2 → ℂ | ν ∈ U ∧
      ∀ i j : Fin 2, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    let c₁ (ν : Fin 2 → ℂ) := ∏ x ∈ Finset.univ.filter (fun x : Fin 2 × Fin 2 => x.1 < x.2),
      Λ x.1 x.2 (1 + n * (ν x.1 - ν x.2))
    have hD₁o : IsOpen D₁ := hUo.inter (isOpen_setOf_forall_analyticAt_affine n 1 Λ)
    have hD₁d : Dense D₁ :=
      hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 1 hΛm) hUo
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, -, hnum⟩ := hloc ν₀
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_analyticAt_normalizingFraction n Λ hΛm ν₀
    have hfrac : ∀ᶠ ν in 𝓝 ν₀, ν ∈ D₁ → q ν ≠ 0 ∧ q ν * c₁ ν = p ν :=
      Filter.Eventually.of_forall fun ν hν => hpq ν hν.2
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₁] ν₀, ‖c₁ ν * Eis ν f g‖ ≤ M := by
      obtain ⟨B, hB, G, hG, heqG⟩ :=
        (hHol ω l hω hl).2
          χ hχ Λ hΛ Eis U hEis hmer f hf g ν₀ hdom hT
      have hbd := (tendsto_order.mp (hG.differentiableAt hB).continuousAt.norm.tendsto).2
        (‖G ν₀‖ + 1) (by linarith)
      refine ⟨‖G ν₀‖ + 1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin, nhdsWithin_le_nhds hbd]
        with ν hνB hνD hνbd
      rw [show c₁ ν * Eis ν f g = G ν from heqG ν ⟨hνB, hνD.1⟩ hνD.2]
      exact hνbd.le
    exact isLocallyUniformHolomorphicAt_of_fraction hWo hν₀W hD₁o hD₁d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hp hq hfrac hpoint
  · intro hexc θ hθ
    let D₀ := {ν : Fin 2 → ℂ | ν ∈ U ∧
      ∀ i j : Fin 2, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    let c₀ (ν : Fin 2 → ℂ) := (∏ x ∈ Finset.univ.filter (fun x : Fin 2 × Fin 2 => x.1 < x.2),
      Λ x.1 x.2 (n * (ν x.1 - ν x.2)))⁻¹
    have hD₀o : IsOpen D₀ := by
      have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
      simp only [zero_add] at h
      exact hUo.inter h
    have hD₀d : Dense D₀ := by
      have h := dense_setOf_forall_analyticAt_affine n 0 hΛm
      simp only [zero_add] at h
      exact hUd.inter_of_isOpen_left h hUo
    obtain ⟨a, -, hane, W, hWo, h0W, ha, H, hH, hbound, -, hnum⟩ := hloc 0
    obtain ⟨C, hC, hCe⟩ := hexc.exists_analyticAt_normalizingFactor hl hχ hΛ
    have hfrac : ∀ᶠ ν in 𝓝 (0 : Fin 2 → ℂ),
        ν ∈ D₀ → (1 : ℂ) ≠ 0 ∧ 1 * c₀ ν = C ν := by
      filter_upwards [hCe] with ν hν hνD
      exact ⟨one_ne_zero, by rw [one_mul]; exact (hν hνD.2).symm⟩
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₀] (0 : Fin 2 → ℂ), ‖c₀ ν * Eis ν f g‖ ≤ M := by
      have hbd := (tendsto_order.mp (hθ f hf g).norm).2 (‖θ f g‖ + 1) (by linarith)
      exact ⟨‖θ f g‖ + 1, hbd.mono fun _ h => h.le⟩
    exact isLocallyUniformHolomorphicAt_of_fraction hWo h0W hD₀o hD₀d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hC analyticAt_const hfrac hpoint

set_option maxHeartbeats 1200000 in
/-- The compact-finite Whittaker continuation and residue for this cover. -/
theorem gaussWhittakerContinuation (hε : Function.Injective ε) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    KPEisensteinWhittakerContinuationKFiniteProperties C.datum 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  refine kpEisensteinWhittakerContinuationKFiniteProperties_of_uniform C.datum 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε
    (C.gaussUniformHolomorphy hε) ?_
  intro ω l _ _ hexc χ hχ Λ hΛ
  exact kpWeil_tendsto_normalizingProduct hζ 0 C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
    ω hexc χ hχ Λ hΛ

end KPRankTwoAdelicCoverData
end Langlands.KazhdanPatterson

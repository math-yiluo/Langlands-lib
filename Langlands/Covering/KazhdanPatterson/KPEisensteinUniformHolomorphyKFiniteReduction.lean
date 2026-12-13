import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteStatement
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction

/-!
# Uniform holomorphy from pointwise Fréchet continuation for compact-finite sections

The cover input provides a Fréchet continuation for the fixed section and the chosen
matrix representation. Gluing its scalar evaluations produces one domain for all group
elements, so the uniform division argument applies without a common domain across sections.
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

/-- Scalar normalized holomorphy implies the five uniform properties for compact-finite
sections of the Kazhdan–Patterson series. -/
def KPEisensteinUniformHolomorphyKFiniteReductionStatement : Prop :=
  KPEisensteinHolomorphyKFiniteStatement.{u} →
    KPEisensteinUniformHolomorphyKFiniteStatement.{u}

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

set_option maxHeartbeats 1600000 in
/-- The residue hypothesis in `KPEisensteinUniformHolomorphyKFiniteStatement` provides scalar bounds
for extending the exceptional normalization holomorphically with compact uniformity. -/
theorem kpEisensteinUniformHolomorphyKFinite_of_scalar_on_cover :
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPEisensteinHolomorphyKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε →
    KPEisensteinUniformHolomorphyKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε := by
  have hCover : KPCoverEisensteinInstanceStatement.{u} :=
    kpCoverEisensteinInstance_of_cover coverEisensteinTheorem
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε hHol
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hproj : Continuous (kpCoverProjection D) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 (kpLinearScheme K r)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  obtain ⟨haar, hhaar⟩ := exists_isCovolumeOneAdeleHaar K
  intro ω l hω hl χ hχ Λ hΛ
  dsimp only
  intro Eis U hEis hmer f hf
  obtain ⟨Ψ, hΨcont, hΨFr⟩ :=
    (hCover K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar).1
      ρ₁ hN hρ₁ hsmooth hcalc ω l hω hl f hf.1 hf.2
  have hdata (t₀ : Fin r → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => Ψ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hΨFr t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM hsmooth hcalc ρ₁ (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hρ₁ R L) (fun t ht g => ?_) ht₀
    rw [Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply, (hF'eq t ht).1]
  obtain ⟨V, hΨmer⟩ := exists_isMeromorphicOn_of_local hdata
  have hmerf := hmer f hf
  have hUo : IsOpen U := (hmerf 1).1
  have hUd : Dense U := (hmerf 1).2.1
  have hΦc (g : D.cocycle.Extension) : ContinuousOn (fun ν => Eis ν f g) U :=
    ((isMeromorphicOn_iff.mp (hmerf g)).2.2.1).continuousOn
  have heq := eq_of_kpContinuations (fun ν hν F hF => hEis ν hν f hf F hF) hΨcont hmerf hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hmerf
    (hΨmer 1).1 (hΨmer 1).2.1 heq hΨFr
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ U) :
      (Continuous (Eis ν₀ f) ∧ IsLeftInvariantUnder (kpCoverRationalLift D σ).range (Eis ν₀ f)) ∧
        IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hUo hUd hν₀ ha hane hΦc hH hbound hprop hnum
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ :=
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
    let D₁ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}
    let c₁ (ν : Fin r → ℂ) := ∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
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
    let D₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    let c₀ (ν : Fin r → ℂ) := (∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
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
    have hfrac : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        ν ∈ D₀ → (1 : ℂ) ≠ 0 ∧ 1 * c₀ ν = C ν := by
      filter_upwards [hCe] with ν hν hνD
      exact ⟨one_ne_zero, by rw [one_mul]; exact (hν hνD.2).symm⟩
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₀] (0 : Fin r → ℂ), ‖c₀ ν * Eis ν f g‖ ≤ M := by
      have hbd := (tendsto_order.mp (hθ f hf g).norm).2 (‖θ f g‖ + 1) (by linarith)
      exact ⟨‖θ f g‖ + 1, hbd.mono fun _ h => h.le⟩
    exact isLocallyUniformHolomorphicAt_of_fraction hWo h0W hD₀o hD₀d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hC analyticAt_const hfrac hpoint

theorem kpEisensteinUniformHolomorphyKFinite_of_holomorphy :
    KPEisensteinUniformHolomorphyKFiniteReductionStatement.{u} := by
  intro hHol K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpEisensteinUniformHolomorphyKFinite_of_scalar_on_cover
    K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    (hHol K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson

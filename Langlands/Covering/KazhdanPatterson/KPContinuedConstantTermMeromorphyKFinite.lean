import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermMeromorphyProof
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction
import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-!
# Meromorphy of the continued Borel constant term for compact-finite sections

The compact-finite case of Bernstein–Lapid, Theorem 2.3, gives the Fréchet continuation
for each section separately. The scalarization of its local charts gives the common domain
needed to compare it with the supplied continuation for that section.
-/

noncomputable section

open private eq_of_kpContinuations exists_uniformDenominator_of_frechet
  regular_of_uniformDenominator from
  Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermMeromorphyProof

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u w

/-- Meromorphy of the Borel constant term on the given Eisenstein domain for every
compact-finite section. Both hypotheses on the continuation use the same section space. -/
def KPContinuedConstantTermMeromorphyKFiniteProperties
    {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
    [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (ε : A →* ℂˣ) : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ S, ∀ g : D.cocycle.Extension,
        letI := D.adelicTopology
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (Eis ν f) g) U

/-- The compact-finite meromorphy assertion for the cover of Kazhdan and Patterson. -/
def KPContinuedConstantTermMeromorphyKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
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
    KPContinuedConstantTermMeromorphyKFiniteProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

set_option maxHeartbeats 1600000 in
/-- Scalarize the Fréchet continuation, compare by the identity theorem, and average
using the local uniform bounds for the regularized series. -/
theorem kpContinuedConstantTermMeromorphyKFinite :
    KPContinuedConstantTermMeromorphyKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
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
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  intro ω l hω hl _ Eis U hEis hmer f hf g
  obtain ⟨Ψ, hΨcont, hFr⟩ :=
    (kpCoverEisensteinInstance_of_cover coverEisensteinTheorem K n hζ r c hc ρ J hJ s hs
      hcoeff hTor hOpen hπ ε haar hε hhaar).1 ρ₁ hN hρ₁ hsmooth hcalc ω l hω hl f hf.1 hf.2
  have hdata (t₀ : Fin r → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => Ψ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hFr t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc ρ₁ (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hρ₁ R L) (fun t ht g => ?_) ht₀
    rw [Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply,
      (hF'eq t ht).1]
  obtain ⟨V, hΨmer⟩ := exists_isMeromorphicOn_of_local hdata
  have hmerf := hmer f hf
  have hUo : IsOpen U := (hmerf 1).1
  have hUd : Dense U := (hmerf 1).2.1
  have hΦc (g : D.cocycle.Extension) : ContinuousOn (fun ν => Eis ν f g) U :=
    ((isMeromorphicOn_iff.mp (hmerf g)).2.2.1).continuousOn
  have heq := eq_of_kpContinuations (fun ν hν F hF => hEis ν hν f hf F hF) hΨcont hmerf hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hmerf
    (hΨmer 1).1 (hΨmer 1).2.1 heq hFr
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ U) :
      (Continuous (Eis ν₀ f) ∧ IsLeftInvariantUnder (kpCoverRationalLift D σ).range (Eis ν₀ f)) ∧
        IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hUo hUd hν₀ ha hane hΦc hH hbound hprop hnum
  refine isMeromorphicOn_borelConstantTerm_of_locallyUniform _ L hLc hL hLrat hUo hUd ?_
    (fun ν₀ hν₀ => (hreg ν₀ hν₀).2) ?_ g
  · intro ν hν
    obtain ⟨hcont, hi⟩ := (hreg ν hν).1
    rw [range_kpCoverRationalLift] at hi
    exact ⟨hcont, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
  · intro ν₀
    obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
    exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩

end Langlands.KazhdanPatterson

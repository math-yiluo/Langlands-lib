import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerTensorLine
import Langlands.Covering.KazhdanPatterson.KPWhittakerSmallDegreeLocal
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance

/-! # The small-degree spherical Whittaker assertion from two inputs -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The compact-finite residue properties give continuity and rational invariance,
while local uniqueness at the selected places gives the common form. -/
theorem kpThetaSphericalWhittakerRankOneKFiniteProperties_of_smallDegree
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hres : KPExceptionalResidueKFiniteProperties D₀ c hOpen hπ hA σ hσ ε)
    (hquad : KPQuadraticExceptionalWhittakerUpperBoundStatement.{u}) (hn : n ≤ 2) :
    KPThetaSphericalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S _ R ψ hψc hψK hψnt
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : UnitaryAdditiveCharacter (Adeles K), Ψ.toAddChar = ψ :=
    ⟨{ toAddChar := ψ
       continuous_toFun := hψc
       nontrivial := fun h => by
         obtain ⟨x, hx⟩ := hψnt
         exact hx (by rw [h]; rfl) }, rfl⟩
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  have hmem : ∀ f : (D₀).cocycle.Extension → ℂ,
      f ∈ kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω ↔
        f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω ∧
          IsInfiniteSubgroupFinite (kpCoverProjection D₀) (kpArchimedeanCompact K (r + 1)) f :=
    fun f => mem_kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ
  let W : Submodule ℂ ((D₀).cocycle.Extension → ℂ) :=
    Submodule.span ℂ (θ '' (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω :
      Set ((D₀).cocycle.Extension → ℂ)))
  have hres' := (hres ω l hω hl hexc χ hχ Λ hΛ Eis U
    (fun ν hν f hf F hF => hEis ν hν f ((hmem f).mpr hf) F hF)
    (fun f hf g => hmero f ((hmem f).mpr hf) g)).2 θ
    (fun f hf g => hθ f ((hmem f).mpr hf) g)
  have hWC : (letI := (D₀).adelicTopology; W ≤ continuousRationalInvariantFunctions σ) := by
    let := (D₀).adelicTopology
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have H := (hres' f ((hmem f).mp hf)).1
    exact ⟨H.1, H.2.2.1⟩
  obtain ⟨L, hL⟩ := exists_dual_kpRealizationTensorSpace_of_local_bounds hζ c hc ρ hJ s hs
    ε hε hOpen hπ σ hσ R Ψ hdiag (fun v =>
      rank_kpWhittakerFunctionals_le_one_of_smallDegree hζ c hc ρ hJ s hs ε hε hOpen hπ σ
        hcoeff ω hexc hquad hn hω hb Ψ hdiag v (R v))
  refine ⟨L, fun T hT hint _ e he _ => ?_⟩
  let := (D₀).adelicTopology
  exact hL T (fun y => hWC (hT y)) hint e he

end Cover

/-- Reduction in degrees one and two to compact-finite residue properties and
the dyadic bound for the double cover of `GL₂`. -/
theorem kpThetaSphericalWhittakerRankOneKFiniteSmallDegree_of_inputs
    (hres : KPExceptionalResidueKFiniteStatement.{u})
    (hquad : KPQuadraticExceptionalWhittakerUpperBoundStatement.{u}) :
    KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement.{u} := by
  intro K _ _ _ n _ hn hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaSphericalWhittakerRankOneKFiniteProperties_of_smallDegree hζ c hc ρ hJ s hs
    hOpen hπ _ _ ε hε hcoeff
    (hres K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hquad hn

end Langlands.KazhdanPatterson

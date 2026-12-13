import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerTensorLine
import Langlands.Covering.KazhdanPatterson.KPWhittakerSmallDegreeLocal
import Langlands.Covering.KazhdanPatterson.KPTranslatedWhittakerLimit

/-! # Spherical Whittaker rank one in small degree from the dyadic upper bound -/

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

/-- The upper bound for the dyadic double cover suffices for the spherical
rank-one assertion in degrees at most two. -/
def KPThetaSphericalWhittakerRankOneKFiniteOfDyadic : Prop :=
  KPQuadraticExceptionalWhittakerUpperBoundStatement.{u} →
    KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement.{u}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem kpThetaSphericalWhittakerRankOneKFiniteOfDyadic :
    KPThetaSphericalWhittakerRankOneKFiniteOfDyadic.{u} := by
  classical
  intro hquad K _ _ _ n _ hn hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have huni := kpExceptionalUniformBounds K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  let := D.adelicTopology
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S _ R ψ hψc hψK hψnt
  let V := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω
  have heq : {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K (r + 1)) f} =
      (V : Set (D.cocycle.Extension → ℂ)) :=
    Set.ext fun _ => (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).symm
  have hlim := translatedWhittakerLimit D c hOpen hπ hA σ hσ ε huni ω l hω hl χ hχ Λ hΛ
  dsimp only at hlim
  rw [heq] at hlim
  have hWC : Submodule.span ℂ (θ '' (V : Set (D.cocycle.Extension → ℂ))) ≤
      continuousRationalInvariantFunctions σ := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact (hlim Eis U hEis hmero ψ hψc hψK f hf hexc θ hθ 1).2.1
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : UnitaryAdditiveCharacter (Adeles K), Ψ.toAddChar = ψ :=
    ⟨{ toAddChar := ψ
       continuous_toFun := hψc
       nontrivial := fun h => by
         obtain ⟨x, hx⟩ := hψnt
         exact hx (by rw [h]; rfl) }, rfl⟩
  have hdiag : ∀ k : K, Ψ (diagonal K k) = 1 := hψK
  obtain ⟨L, hL⟩ := exists_dual_kpRealizationTensorSpace_of_local_bounds hζ c hc ρ hJ s hs
    ε hε hOpen hπ σ hσ R Ψ hdiag (fun v =>
      rank_kpWhittakerFunctionals_le_one_of_smallDegree hζ c hc ρ hJ s hs ε hε hOpen hπ σ
        hcoeff ω hexc hquad hn hω hb Ψ hdiag v (R v))
  refine ⟨L, fun T hT hint _ e he _ => ?_⟩
  exact hL T (fun y => hWC (hT y)) hint e he

end Langlands.KazhdanPatterson

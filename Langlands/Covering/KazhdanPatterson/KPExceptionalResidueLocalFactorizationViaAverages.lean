import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsOfKFinite

/-! # Local factorization on all smooth sections by compact averaging -/
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.FiniteVectors

set_option backward.isDefEq.respectTransparency true
open scoped Classical

universe u

/-- The compact-finite global kernel comparison suffices for smooth local factorization. -/
def KPExceptionalResidueLocalFactorizationViaAverages : Prop :=
  KPExceptionalGlobalKernelKFiniteStatement.{u} → KPExceptionalResidueLocalFactorizationStatement.{u}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem kpExceptionalResidueLocalFactorizationViaAverages :
    KPExceptionalResidueLocalFactorizationViaAverages.{u} := by
  intro hK K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs
    hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  by_cases hr : Subsingleton (Fin r)
  · as_aux_lemma =>
      let μ := adeleCovolumeHaar K
      have hk := kpExceptionalGlobalKernelSmallRank D c hOpen hπ hA σ hσ ε μ hr
      have hc' := kpEisensteinSmallRankContinuation D c hOpen hπ hA σ hσ ε μ hr
      have hLong := kpExceptionalLongResidueLocalFactorizationStatement_holds K n hζ r c hc ρ J hJ s hs
        hcoeff hTor hOpen hπ ε hε μ hμA
      exact kpExceptionalResidueLocalFactorizationProperties_of_inputs hζ c hc ρ hJ s hs
        hOpen hπ σ hσ ε hε μ hk hc' hLong
  have hpos : 0 < r := Nat.pos_of_ne_zero (fun e => hr (e.symm ▸ inferInstanceAs (Subsingleton (Fin 0))))
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hE hm θ hθ
  obtain ⟨Ĩ, hlin, hprop⟩ := exists_longMap_kFinite D c hOpen hπ hA σ hσ ω hμA
    (hK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    (kpEisensteinContinuationKFinite K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε
      (adeleCovolumeHaar K) hε hμA)
    hω hl hexc hχ hΛ (Eis := Eis) (U := U) (fun ν hν f hf => hE ν hν f hf.1)
    (fun f hf => hm f hf.1) (θ := θ) (fun f hf => hθ f hf.1)
  intro v Dv hDv P hP g hg
  refine fun μ hμ I hI f hf => ?_
  refine kpEisensteinSections_le_iSup_range hζ c hc ρ hJ s hs hcoeff v hTor
    hOpen hπ hε hω Dv hDv P hP ?_ f hf
  intro T hT
  let j := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
  have hcomm (x) (b : infiniteCompactPreimage (kpNumberFieldAdelicProjection D)) :
      Commute (j x) (b : D.cocycle.Extension) := by
    obtain ⟨y, _, hy⟩ := b.property
    have hb := mem_localCommutant_of_eq_ofInfinite D v (w := b.val) (x := y) hy.symm
    exact (D.mem_localCommutant.mp hb) _
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  apply Set.mem_ofPred.mpr
  with_reducible
    refine And.intro hT (fun z hz => ?_)
  with_reducible_and_instances
    refine residue_intertwiner_eq_zero_of_archimedeanFinite D c hOpen hπ hA σ hσ hpos _ j hcomm
      hω hl Eis U hE hm Λ hΛm θ hθ z ?_ T hT
  intro T' hT'
  have hTx := hT'.1
  with_reducible
    exact (hprop (T' z) (hTx z)).2.2.mpr (longMap_eq_zero_kFinite hζ c hc ρ hJ s hs hOpen hπ
      σ hσ ω hε hl hexc hlin (fun f hf => (hprop f hf).1) (fun f hf => (hprop f hf).2.1)
      v Dv P hP hg (μ := μ) hμ (I := I) hI (T := T') hT' (x := z) hz)

end Langlands.KazhdanPatterson

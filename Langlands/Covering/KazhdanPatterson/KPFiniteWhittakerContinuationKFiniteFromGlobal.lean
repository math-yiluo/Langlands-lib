import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationKFiniteStatement

/-! # Compact-finite Whittaker continuation for the finite coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.CentralCover (IsInfiniteSubgroupFinite)

attribute [local instance] trivialCoefficientAction

universe u

/-- The reduction of compact-finite Corollary II.2.4 to the two global assertions of
compact-finite Theorem II.2.3. -/
def KPFiniteWhittakerContinuationKFiniteFromGlobal : Prop :=
  KPEisensteinWhittakerContinuationKFiniteStatement.{u} →
    KPFiniteWhittakerContinuationKFiniteStatement.{u}

/-- Convert the global compact-finite section condition to submodule membership
throughout, including in the residue hypothesis. -/
theorem kpFiniteWhittakerContinuationKFinite_of_eisensteinWhittakerContinuationKFinite
    : KPFiniteWhittakerContinuationKFiniteFromGlobal.{u} := by
  intro h K _ _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor D _ _ hOpen hπ ε j hε hj
  have h23 := h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  refine kpFiniteWhittakerContinuationKFiniteProperties_of_eisensteinWhittakerOnSections
    D c hOpen hπ _ _ _ ε ?_ j (fun v => (hj v).2)
  intro ω l hω hl χ hχ Λ hΛ
  have hS := h23 ω l hω hl χ hχ Λ hΛ
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have he : {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f} =
      (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω :
        Set (D.cocycle.Extension → ℂ)) :=
    Set.ext fun f => (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).symm
  dsimp only at hS
  rw [he] at hS
  exact hS

end Langlands.KazhdanPatterson

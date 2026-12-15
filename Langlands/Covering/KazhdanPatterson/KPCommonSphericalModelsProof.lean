import Langlands.Covering.KazhdanPatterson.KPCommonSphericalModelsStatement
import Langlands.Covering.KazhdanPatterson.KPGenuineArchimedeanFactorProof
import Langlands.Representation.CuspidalSupport.AssociationReduction

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField _root_.Topology
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 1500000 in
/-- The nonvanishing and dimension bound for the fixed genuine summand
apply to the shared model before transport to the original local cover. -/
theorem kpCommonSphericalModels : KPCommonSphericalModelsStatement := by
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff hTor _ _ A hOpen hproj ν hν hf ε hε V hV common
  have hco : Tendsto (Sum.inl : Langlands.Global.FinitePlace K → KTheory.NumberFieldPlace K)
      cofinite cofinite := Sum.inl_injective.tendsto_cofinite
  have hgood := kpDiscreteSphericalComponent K n hζ m c hc ρ J hJ s hs hcoeff hTor hOpen hproj ν hν
    hf V hV.2.2.1
  filter_upwards [hgood, hco.eventually hOpen] with v hv ho
  intro X hx i
  obtain ⟨U, _, _, π, D, he, hirr, ha, hi, hx⟩ := hx
  let := D.topology
  let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm
  refine ⟨ho, isCompact_kpLiftedLevel A v hv.1 (hproj _) ho, U, inferInstance, inferInstance,
    π.comp e.toMonoidHom, kpTransportedAdmissible π e he ha,
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff π e).mpr hirr,
    kpIsotypicPullback (π := π) (k := kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) e
      (A.localEmbedding i) (kpFactorApply
        (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)
        (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ) (A.localEmbedding i)
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)
        (kpFinitePlaceAdelicEmbedding_apply hζ c hc ρ hJ s hs v)) hx, ?_⟩
  rw [fixedVectors_comp_eq_map]
  refine ⟨(hv.2 D he).2.2 U π ha.1 hi, ?_⟩
  exact kpDiscreteSphericalLine K n hζ m c hc ρ J hJ s hs hcoeff v hv.1 D
    (kpFinitePlaceCoefficientCharacter hζ v ε hε) U π hirr ha
    (kpFinitePlace_genuine_of_isotypic hζ v c hc ρ hJ s hs hε hV hi hirr)

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPCuspidalGenericQuotientReductionStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceReduction
import Langlands.Covering.KazhdanPatterson.KPCuspidalGenericComponent
import Langlands.Covering.KazhdanPatterson.KPMeticComponentComparison

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Use a generic quotient to choose a single irreducible metic witness. -/
theorem irreducibleMetic_of_genericQuotient (hq : KPGenericMeticQuotientStatement)
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n r' : ℕ} [NeZero n] {c : ℤ} (hA : KPMezoAssumptionOne n (r' + 1) c)
    {S : CuspidalOperatorRealization K r'} (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    {v : HeightOneSpectrum (𝓞 K)}
    {ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
    (he : Continuous ev) (he' : Continuous ev.symm) (hm : IsKPMeticLocalComponent n S v ev) :
    IsKPIrreducibleMeticLocalComponent n S v ev := by
  obtain ⟨W, hW, mW, π, ψ, hπ, hg⟩ := kpCuspidalGenericComponent K r' S hS v ev he he'
  obtain ⟨A, hA', mA, ρ, hρ, q, hs⟩ :=
    (IsCuspidalRealizationLocalComponent.metic_iff_quotient_presentation ev hπ hg.1).mp hm
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion := by
    constructor
    intro a b h
    exact Nat.cast_injective (R := FiniteCompletion K v) (by simpa using congrArg ev.symm h)
  exact ⟨W, hW, mW, π, hπ, hq _ n r' (fun i hi hr => (hA i hi hr).1) A W ρ π ψ hρ hg q hs,
    hg.1⟩

/-- Apply lifting to irreducible metic witnesses within the range of Assumption 1. -/
theorem kpCuspidalGlobalCorrespondence_of_genericQuotient :
    KPCuspidalGenericQuotientReductionStatement := by
  intro hq hlocal htrace
  refine kpCuspidalGlobalCorrespondence_of_restricted_local ?_ htrace
  intro K _ _ _ n _ hζ r' hr c hA hc ρ hcoeff v ε hε ev he he' heK S hS hm
  exact hlocal K n hζ r' hr c hc ρ hcoeff v ε hε ev he he' heK S
    (irreducibleMetic_of_genericQuotient hq hA hS he he' hm)

end Langlands.KazhdanPatterson

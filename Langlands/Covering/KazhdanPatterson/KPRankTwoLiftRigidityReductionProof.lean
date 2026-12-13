import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftRigidityReductionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftCharacters

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 1500000 in
/-- Reduce equality of the two global subspaces to multiplicity one after recovering
one common genuine local representation from the two lift identities. -/
theorem kpRankTwoLiftRigidityReduction : KPRankTwoLiftRigidityReductionStatement := by
  intro support localChar mult K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc
    ε hε ν hν hne hfin V V' hV hV' hlifts
  refine mult K n hζ hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε ν hν hne hfin V V' hV hV' ?_
  filter_upwards [hlifts] with v hv
  obtain ⟨Wt, W, Wt', W', _, _, _, _, _, _, _, _, τt, τ, τt', τ', hi, hi',
    ⟨D, hd, hl⟩, ⟨D', hd', hl'⟩, he⟩ := hv
  have hl'' := hl'.change_split (kpLocalTopology_eq hd' hd)
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨e⟩ := rankTwo_equiv_of_characterLifts support localChar
    (HeightOneSpectrum.adicAbv K v).Completion n (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl)
    (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    D (kpFinitePlaceCoefficientCharacter hζ v ε hε) hl hl'' he
  exact ⟨Wt, _, _, τt, D, hd, hl.1, hl.2.2.2.choose, hi, hi'.of_precomp_equiv e⟩

end Langlands.KazhdanPatterson

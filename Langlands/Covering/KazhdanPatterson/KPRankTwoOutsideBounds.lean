import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceBound
import Langlands.Covering.KazhdanPatterson.KPRankTwoOutsideEmbedding
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceInducingData
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open WeilHilbertSymbol

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
    (v : HeightOneSpectrum (𝓞 K))

local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Gv" => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "jv" => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs

variable [CompactSpace (AdeleQuotient K)]

set_option maxHeartbeats 2600000 in
/-- At a tame place a spherical model supplies parameters witnessing the embedding,
Hermitian symmetry and the trace estimate simultaneously. -/
theorem boundedOutsideParameters_of_spherical
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {Y : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    ∀ (D : LocalSplitData (projection Gv)),
      IsKPNormalizedIntegralSplitData Gv D (kpFinitePlace_natCast_ne_zero v) →
    letI := D.topology
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (Gv).Extension W),
      IsSmooth π → IsKPL2RightTranslationIsotypic ν hν π jv Y → π.IsIrreducible →
      fixedVectors π D.lift.range ≠ ⊥ →
      ∃ z, KPOutsidePrincipalEmbedding hζ v C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ν hν Y z ∧
        RankTwoMoments.Hermitian z ∧ ‖RankTwoMoments.trace z‖ ≤ rankTwoTraceBound Fv n := by
  let := C.topology
  intro ν hν Y hY D hD
  let := D.topology
  intro W _ _ π hs his hi hk
  have hg := (kpTraceIsotypic C v hY π his hi).2
  let L : KPGenuineSmoothRep.{0,0} Gv D.topology εv := ⟨SmoothRep.of π hs, hg⟩
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨P, he, hp⟩ := exists_rankTwo_spherical_embedding Hv (C.twisted_diagonal_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) hD L hi ⟨x, hne, hx⟩
  have hb := P.rankTwoSphericalPair_bounds Hv (C.twisted_diagonal_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) hD (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (Or.inr rfl)
    (kpFinitePlace_residue_natCast_ne_zero v hv) L he (kpTraceIsotypic C v hY π his hi).1 x hne hx
  exact ⟨_, ⟨D, C.twisted_diagonal_zero v, P, C.isHomeomorph_twisted v D, hp, L, hi, his, he⟩, hb⟩

set_option maxHeartbeats 1000000 in
/-- Outside a finite set depending on the summand, its inducing parameters obey
a trace bound independent of the summand. -/
def HasCofiniteBoundedOutsideParameters : Prop :=
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν} [IsFiniteMeasure ν]
      {Y : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ z, KPOutsidePrincipalEmbedding hζ v C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ν hν Y z ∧
        RankTwoMoments.Hermitian z ∧ ‖RankTwoMoments.trace z‖ ≤
          rankTwoTraceBound (HeightOneSpectrum.adicAbv K v).Completion n

set_option maxHeartbeats 3000000 in
/-- Each genuine discrete summand has bounded Hermitian parameters almost everywhere. -/
theorem eventually_boundedOutsideParameters : C.HasCofiniteBoundedOutsideParameters := by
  let := C.topology
  let := C.group
  intro ν hν hfin Y hY
  filter_upwards [kpDiscreteSphericalComponent K n hζ 1 0 C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff
    C.hTor C.levels C.proj ν hν hfin Y hY.2.2.1] with w hw
  obtain ⟨D, hD, hlev⟩ := C.exists_normalized_twisted_level w hw.1
  have hd := C.isHomeomorph_twisted w D
  let := D.topology
  obtain ⟨U, _, _, π, ha, his, hi⟩ := kpDiscreteFiniteComponent K n hζ 1 0 C.hc C.ρ C.J C.hJ
    C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin w D hd Y hY.2
  apply C.boundedOutsideParameters_of_spherical w hw.1 hY D hD π ha.1 his hi
  rw [hlev]
  exact (hw.2 D hd).2.2 U π ha.1 his

end KPTraceCoverData
end Langlands.KazhdanPatterson

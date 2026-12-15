import Langlands.Covering.KazhdanPatterson.KPRankTwoTameOutside
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalCharacter

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic RankTwoMoments KPTraceCoverData
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The shared local model condition for two genuine rank-two discrete summands
with tame fixed vectors can be read from any pairs giving their standard scalars. -/
def KPTameCommonPairStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let σ := kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  let j := kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs
  letI := C.topology
  letI := (C.tameSplit v hv).topology
  letI : MeasurableSpace σ.Extension := borel _
  ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
    (μ : Measure σ.Extension) [μ.IsHaarMeasure] (X Y : Submodule ℂ (Lp ℂ 2 ν)),
  IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
  IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
  C.tameFixed v hv hν X → C.tameFixed v hv hν Y →
  let T := LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K v).Completion
  let u := C.tameParameter v hv hν μ T.uniformizerUnit
  let E := CompletionPadic.padicField v
  ∀ x y : Pair, RankTwoTameScalars E (u X) T.residueCardinality x →
    RankTwoTameScalars E (u Y) T.residueCardinality y →
    (RankTwoMoments.trace x = RankTwoMoments.trace y ∧ det x = det y ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ σ.Extension V)
        (D : LocalSplitData (projection σ)),
        @IsHomeomorph _ _ _ D.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ).symm) ∧
        τ.IsIrreducible ∧ (letI := D.topology; IsAdmissible τ) ∧
        IsKPL2RightTranslationIsotypic ν hν τ j X ∧ IsKPL2RightTranslationIsotypic ν hν τ j Y)

end Langlands.KazhdanPatterson

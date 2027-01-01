import Langlands.Covering.KazhdanPatterson.KPTruncatedGramFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPCompactGramInterpolationProof
import Langlands.Covering.KazhdanPatterson.KPTruncationCompactAverageProof
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Global.AdelicNormOneHeckePairing
import Langlands.Global.ArthurTruncationFixedPoint

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.EisensteinConstantTerm
  Langlands.Automorphic.GroupSchemeFunctions

/-- Two left finite kernels reproduce the mixed integrals at all of the chosen parameters. -/
theorem kpTruncatedGramFinite : KPTruncatedGramFiniteStatement := by
  intro F _ _ G _ _ _ d hs T i _ ν hG hi hν D K hK hρ hk f hf hinv I _ p u v hu hv L M B hU hV
  have : CompactSpace L := isCompact_iff_compactSpace.mp hk.isMaximalCompact_comap_ofInfinite.1
  have : SecondCountableTopology (InfiniteAdelicGroupPoints F G) :=
    InfiniteAdelicGroupPoints.secondCountableTopology F G
  have : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let m : Measure L := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure m := by
    constructor
    have h : Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts L)
        ((⊤ : TopologicalSpace.PositiveCompacts L) : Set L) = 1 := Measure.haarMeasure_self
    simpa [m] using h
  have : IsFiniteMeasure M :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  have hL : ∀ k : L, ofInfinite F G k ∈ K := fun k => k.property
  let z : L → normOneSubgroup F G := fun k =>
    ⟨ofInfinite F G k,compactSubgroup_le_normOneSubgroup F G K hK.isCompact (hL k)⟩
  let r := fun k : L => LeftCosetSpace.rightTranslate (rationalNormOneSubgroup F G) (z k)
  have hz : Continuous z := ((ofInfinite F G).continuous.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous (Function.uncurry r) :=
    continuous_smul.comp ((MulOpposite.continuous_op.comp (hz.comp continuous_fst)).prodMk continuous_snd)
  have h1 : ∀ x, r 1 x = x := by
    have hz1 : z 1 = 1 := Subtype.ext (map_one (ofInfinite F G))
    intro x
    unfold r
    rw [hz1, LeftCosetSpace.rightTranslate_one]
  have hm : ∀ k, MeasurePreserving (r k) M M := by
    let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
    exact fun k => measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (z k)
  obtain ⟨a,b,ha,hb,he⟩ := kpCompactGramInterpolation L m (NormOneRationalQuotient F G) M
    r hr h1 hm I (B u) (B v) hU hV
  have havg := kpTruncationCompactAverage F G d hs T i ν hG hi hν D K hK hρ L m hL
  have hB (w : C(L, ℂ)) (t : AdelicGroupPoints F G → ℂ) (ht : IsAdelicTestFunction F G t) (j : I) :
      B (leftCompactKernelAverage m w t) j = fun x => ∫ k, w k * B t j (r k x) ∂m := by
    funext x
    refine ((havg w t ht).2.2 f hf hinv (p j) x.out.val).2.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => congrArg (w k * ·) ?_)
    have htr : IsLeftInvariantUnder F G (rationalSubgroup F G)
        (truncation hG hi D hK hρ (p j) (rightConvolution F G t f)) :=
      fun _ h y => Idempotence.truncation_rational_mul hG hi hν D hK hρ (p j) _
        (rightConvolution_isLeftInvariantUnder hinv) h y
    symm
    conv_lhs => rw [← Quotient.out_eq x]
    exact normOneRationalRestriction_mk htr (x.out * z k)
  refine ⟨leftCompactKernelAverage m a u,leftCompactKernelAverage m b v,
    (havg a u hu).1,(havg a u hu).2.1 ha,(havg b v hv).1,(havg b v hv).2.1 hb,fun j => ?_⟩
  rw [hB a u hu j,hB b v hv j]
  exact he j

end Langlands.KazhdanPatterson

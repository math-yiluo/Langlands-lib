import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceQuotientHaar
import Langlands.Analysis.Local.SubgroupCompactOpenHaar
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Topology.CompactNormCharacter

/-! # The source Haar measure on the split centre of a literal Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.Plancherel.WaldspurgerSourceNormalization

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (s : T.toGrp ⟶ m.scheme) (hs : IsSplitComponent s)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

set_option hygiene false in
local notation "CM" => m.splitCenter s

/-- The inclusion of the split centre `A_M` of the literal Levi into `G(F)`. -/
abbrev splitCenterEmbedding : CM →* rationalPoints G :=
  (levi p).subtype.comp (CM).subtype

include hs in
omit [LocallyOfFiniteType G.X.hom] in
theorem isClosedEmbedding_splitCenterEmbedding :
    Topology.IsClosedEmbedding (splitCenterEmbedding m s) :=
  (isClosed_levi_of_model m).isClosedEmbedding_subtypeVal.comp
    (isClosed_splitCenter m s hs).isClosedEmbedding_subtypeVal

/-- The Haar measure on the split centre `A_M` giving mass one to `A_M ∩ K`. -/
def splitCenterSourceHaar : Measure CM :=
  Haar.compactOpenHaarAlong K hK (splitCenterEmbedding m s)
    (isClosedEmbedding_splitCenterEmbedding m s hs)

instance splitCenterSourceHaar_isHaarMeasure :
    (splitCenterSourceHaar m s hs K hK).IsHaarMeasure :=
  Haar.compactOpenHaarAlong_isHaarMeasure K hK _ _

instance splitCenterSourceHaar_regular : (splitCenterSourceHaar m s hs K hK).Regular :=
  Haar.compactOpenHaarAlong_regular K hK _ _

/-- The split centre is closed in the locally compact second countable group `G(F)`, so it is
σ-compact and its Haar measure is σ-finite. -/
instance splitCenterSourceHaar_sigmaFinite : SigmaFinite (splitCenterSourceHaar m s hs K hK) := by
  have : LocallyCompactSpace CM :=
    (isClosedEmbedding_splitCenterEmbedding m s hs).locallyCompactSpace
  have : SecondCountableTopology (levi p) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology CM := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace CM := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _

/-- The split centre is commutative, so its Haar measure is right invariant. -/
instance splitCenterSourceHaar_isMulRightInvariant :
    (splitCenterSourceHaar m s hs K hK).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h : (fun x : CM => x * g) = (fun x => g * x) :=
    funext fun x => Subtype.ext
      (Subgroup.mem_center_iff.mp (m.splitCenter_le_center s hs x.2) g).symm
  rw [h]
  exact map_mul_left_eq_self _ g

/-- The mass-one normalization: `A_M ∩ K` has measure one. -/
theorem splitCenterSourceHaar_trace :
    splitCenterSourceHaar m s hs K hK {c : CM | ((c : levi p) : rationalPoints G) ∈ K} = 1 :=
  Haar.compactOpenHaarAlong_mass K hK _ _

/-- **The norm kernel of the split centre.** If every element of `A_M ∩ M¹` lies in `K`, then
`A_M ∩ M¹` has measure one: it is then exactly `A_M ∩ K`, since every compact subgroup of `M`
lies in the kernel `M¹` of the norm characters. -/
theorem splitCenterSourceHaar_normKernel
    (hmass : ∀ c : levi p, c ∈ CM → c ∈ commonNormKernel m.normCharacters →
      (c : rationalPoints G) ∈ K) :
    splitCenterSourceHaar m s hs K hK
      (Subtype.val ⁻¹' (commonNormKernel m.normCharacters : Set (levi p))) = 1 := by
  have hset : (Subtype.val ⁻¹' (commonNormKernel m.normCharacters : Set (levi p)) : Set CM) =
      {c : CM | ((c : levi p) : rationalPoints G) ∈ K} := by
    ext c
    constructor
    · intro hc
      exact hmass c.1 c.2 hc
    · intro hc
      refine (mem_commonNormKernel _ _).mpr fun j => ?_
      exact Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact (m.normCharacters j)
        (m.continuous_normCharacters j) (leviLevel p K.toSubgroup)
        (isCompact_leviLevel p K.toSubgroup hK) hc
  rw [hset]
  exact splitCenterSourceHaar_trace m s hs K hK

/-- **The Weil quotient of the source measures.** For the Haar measure of the literal Levi with
`K ∩ M` of mass one and the Haar measure of the split centre with `K ∩ A_M` of mass one, the
compatible quotient measure on `A_M \ M` is the source quotient Haar measure, which gives the
image of `K ∩ M` mass one. -/
theorem exists_isCompatible_splitCenterSourceHaar [(m.splitCenter s).Normal]
    [MeasurableSpace (levi p ⧸ m.splitCenter s)] [BorelSpace (levi p ⧸ m.splitCenter s)]
    [MeasurableSpace (LeftQuotient CM)] [BorelSpace (LeftQuotient CM)]
    [(Haar.subgroupCompactOpenHaar K hK (levi p) (isClosed_levi_of_model m)).IsMulRightInvariant] :
    ∃ nuQ : Measure (LeftQuotient CM),
      IsCompatible CM (Haar.subgroupCompactOpenHaar K hK (levi p) (isClosed_levi_of_model m))
        (splitCenterSourceHaar m s hs K hK) nuQ ∧
      nuQ.map (normalLeftQuotientHomeomorph CM) = m.sourceQuotientHaar s K hK := by
  have : LocallyCompactSpace (levi p) := (isClosed_levi_of_model m).locallyCompactSpace
  have : SecondCountableTopology (levi p) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨nuQ, hnuQ⟩ := compatibleMeasureExists CM (isClosed_splitCenter m s hs)
    (Haar.subgroupCompactOpenHaar K hK (levi p) (isClosed_levi_of_model m))
    (splitCenterSourceHaar m s hs K hK)
  refine ⟨nuQ, hnuQ, ?_⟩
  exact ((normalizedQuotientHaar_iff_eq_weil CM (K.comap (levi p).subtype continuous_subtype_val)
    (isClosed_splitCenter m s hs) (isCompact_leviLevel p K.toSubgroup hK)
    (Haar.subgroupCompactOpenHaar K hK (levi p) (isClosed_levi_of_model m))
    (splitCenterSourceHaar m s hs K hK) (m.splitCenter_le_center s hs) nuQ hnuQ
    (Haar.subgroupCompactOpenHaar_mass K hK (levi p) (isClosed_levi_of_model m))
    (splitCenterSourceHaar_trace m s hs K hK) (m.sourceQuotientHaar s K hK)).mp
    (m.sourceQuotientHaar_normalized s K hK)).symm

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure

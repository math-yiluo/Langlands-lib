import Langlands.Covering.KazhdanPatterson.KPRankTwoEllipticPeriodBalance
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitBalanceAffine

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported
open private root_coroot_eval from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine

section Exhaustion
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 5000000
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Γ" => canonicalRationalSubgroup F G
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ

/-- Every point is eventually in the translated height window. -/
theorem eventually_mem_splitQuotientCutoff (b : H) (q : LeftQuotient Δ) :
    ∀ᶠ r : ℝ in atTop, q ∈ C b r := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY : 0 < RealTorusSpace.eval (T) α₀ Y := by rw [root_coroot_eval]; norm_num
  obtain ⟨c,hc⟩ := exists_commonCuspHeight hG hi (𝓕).generic hK hρ Y (by simpa [hα] using hY)
  obtain ⟨x,hx⟩ := (canonicalNormOneQuotientHomeomorph F G hG).surjective
    (LeftCosetSpace.rightTranslate Γ b (periodQuotientHomeomorph F 1 q))
  filter_upwards [eventually_mem_quotientCutoff hi hK hρ α₀ Y hα hY hc x] with r hr
  exact ⟨x,hr,hx⟩

end Exhaustion

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K
variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) P)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "W" => placeSplitOrbitIntegral K hK hρ hmax
local notation "J" => splitQuotientCutoff K hK hρ
variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
local notation "P₀" => RegularSplitPair K
local notation "L" => splitPairsOver (ordinaryClasses K F)
local notation "D₀" => splitPeriodPairs C F U

variable (C F U) in
/-- Difference of the periods with the two remainder sums removed. This retains
all ordinary split classes with distinct entries, even those with singular power. -/
def regularPeriodDifference (A : Set (LeftQuotient Δ)) : ℂ :=
  ordinaryDiagonalPeriod F A - n * C.coveringPeriod U A -
    (ordinaryRemainderPeriod F A n - n * coverRemainderPeriod C U A)

variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
  [SecondCountableTopology (AdelicGL K 2)]
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "η₀" => fun s => (splitDiagonalMeasures K m s).orbital
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
local notation "E" => fun S : Finset (FinitePlace K) =>
  ∀ s : P₀, OrbitEvaluationData S (δ s.val) ((η₀) s)
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
include hν

/-- The difference from the split slope converges to an explicit weighted
sum for any sufficiently large finite selection of places. -/
theorem tendsto_regularPeriodDifference (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S,
      Tendsto (fun r : ℝ => regularPeriodDifference C F U (J b r) - (r : ℂ) *
        (c₀ / (2 * n) * (2 * splitExcess n L (splitOrbitIntegral K m.orbital F)))) atTop
        (𝓝 (-(c₀ / (2 * n)) *
          (splitExcess n L (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) +
            splitLocalDifferences α hK hρ hmax T a f u F U m b e))) := by
  have hel := tendsto_ellipticPeriodBalance α hν h hT (isCompact_splitQuotientCutoff K hK hρ b)
    (eventually_mem_splitQuotientCutoff K hK hρ b)
  filter_upwards [splitPeriod_balance_affine α hK hρ hmax m b hν h hT] with S hS
  intro e
  let v := -(c₀ / (2 * n)) *
    (splitExcess n L (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) +
      splitLocalDifferences α hK hρ hmax T a f u F U m b e)
  have hv := hel.add_const v
  rw [zero_add] at hv
  refine hv.congr' ?_
  filter_upwards [hS e] with r hr
  dsimp only [regularPeriodDifference, v]
  rw [hr, outsideSplit_balance]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments

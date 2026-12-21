import Langlands.Covering.KazhdanPatterson.KPRankTwoBadClassWindows
import Langlands.Covering.KazhdanPatterson.KPRankTwoBadLiftTranslation
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRemainder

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
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "J" => splitQuotientCutoff K hK hρ
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "Z" => twistedCentralizer (MonoidHom.id _)
open NormalizedTwoCocycle.Extension (inl)

variable {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
variable (C U) in
/-- Contribution of the classes that fail regular semisimplicity on the covering side. -/
def coverSingularPeriod (A : Set (LeftQuotient Δ)) : ℂ :=
  ∑ d ∈ singularClasses (coveringClasses C U), coveringClassPeriod C U A d

variable (hu : kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp
  (inl C.datum.cocycle)) C.ε U)
include hν hu

/-- A regular class in the covering remainder has zero period for all large cutoffs. -/
theorem eventually_coveringClassPeriod_zero (d : ConjClasses X) (hd : IsRegularClass d)
    (hs : ¬ IsRegularSplitPower n d) (he : ¬ IsRegularEllipticPower n d) :
    ∀ᶠ r : ℝ in atTop, coveringClassPeriod C U (J b r) d = 0 := by
  have hA := U.hasCompactSupport.image
    (kpSplitCentreQuotientProjection_isOpenQuotientMap C.datum C.levels C.proj (Nat.succ_ne_zero 1)).continuous
  by_cases h : d ∈ Set.range splitPairClass
  · obtain ⟨s,rfl⟩ := h
    have hx := (isRegularClass_mk (δ s.val)).mp hd
    have hb := not_good_of_coverRemainder C _ hx hs he
    filter_upwards [eventually_split_window K hK hρ b s.val s.property hA] with r hr
    refine coveringClassPeriod_bad_eq_zero C hν _ hx hb U hu (isCompact_splitQuotientCutoff K hK hρ b r)
      (centralizer_rationalDiagonal K s.val s.property) (fun t => ?_)
    refine ⟨diagonalDegreeCorrection K n t, ?_⟩
    have hw := hr (diagonalDegreeCorrection K n t ^ n * t) (diagonalDegree_correction K n t)
    simp only [Subgroup.coe_mul, Subgroup.coe_pow] at hw
    exact hw
  obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
  have hx := (isRegularClass_mk x).mp hd
  have hb := not_good_of_coverRemainder C _ hx hs he
  have hxe := regular_elliptic_of_not_split x hx h
  filter_upwards [eventually_elliptic_window K hK hρ b x hxe hA] with r hr
  refine coveringClassPeriod_bad_eq_zero C hν _ hx hb U hu (isCompact_splitQuotientCutoff K hK hρ b r)
    (S := Z (R x)) rfl (fun t => ⟨1,fun g hg => ?_⟩)
  have ht : t.val⁻¹ * R x * t.val = R x := t.property
  refine iff_of_true (hr _ ?_) (hr g hg)
  rw [Subgroup.coe_one,one_pow,one_mul,mul_inv_rev,mul_assoc g⁻¹,mul_assoc g⁻¹,
    ← mul_assoc (t.val⁻¹ * R x),ht,← mul_assoc]
  exact hg

/-- For an anti-genuine test the full covering remainder eventually equals its
singular part on the translated height windows. -/
theorem eventually_coverRemainderPeriod_eq_singular :
    ∀ᶠ r : ℝ in atTop, coverRemainderPeriod C U (J b r) = coverSingularPeriod C U (J b r) := by
  let L := (coveringClasses C U).filter fun d => ¬ IsRegularSplitPower n d ∧ ¬ IsRegularEllipticPower n d
  have hsub : singularClasses (coveringClasses C U) ⊆ L := by
    intro d hd
    obtain ⟨hd,hn⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd,fun h => hn ?_,fun h => hn ?_⟩
    · obtain ⟨s,hi,rfl⟩ := h
      exact (isRegularClass_mk (δ s.val ^ n)).mpr ((regular_splitPower_iff n s).mpr hi)
    · obtain ⟨x,hx,rfl⟩ := h
      exact (isRegularClass_mk (x ^ n)).mpr hx.1
  have hz : ∀ᶠ r : ℝ in atTop, ∀ d ∈ L, d ∉ singularClasses (coveringClasses C U) →
      coveringClassPeriod C U (J b r) d = 0 := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    obtain ⟨hmem,hs,he⟩ := Finset.mem_filter.mp hd
    by_cases hreg : IsRegularClass d
    · filter_upwards [eventually_coveringClassPeriod_zero hK hρ b hν hu d hreg hs he] with r hr
      exact fun _ => hr
    exact Eventually.of_forall fun _ hn => (hn (Finset.mem_filter.mpr ⟨hmem,hreg⟩)).elim
  filter_upwards [hz] with r hr
  exact (Finset.sum_subset hsub hr).symm

end Langlands.KazhdanPatterson.RankTwoMoments

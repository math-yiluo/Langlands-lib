import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanCentralizer
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanPeriods
import Langlands.Global.AdelicLocalFinitenessChamberSlabs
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
local notation "𝓕" => family K 2
local notation "e" => adelicHomeomorph K 2
local notation "z" => splitHeight K hK hρ
local notation "A₀" => AdelicGroupPoints K GLG
open Langlands.GeneralLinear.BlockShape (singletons singletons_unipotentSubgroup)
open AdelicSubgroupPoints _root_.CategoryTheory

theorem splitShear_mem_standardUnipotent (t : Adeles K) :
    (e).symm (splitShear t) ∈ adelicPoints K GLG (standardUnipotent (𝓕).i (𝓕).ν ∅) := by
  have hu : standardUnipotent (𝓕).i (𝓕).ν ∅ =
      SubgroupFunctor.range ((𝓕).iU (blockIndex K 2 (singletons 2)) ≫ (𝓕).p (blockIndex K 2 (singletons 2))) := by
    rw [← singletonBlockIndex_empty K, range_iU_comp_p_blockIndex]
    with_unfolding_all exact (blockStructure K 2 (singletons 2)).2.2
  rw [hu, mem_adelicPoints_unipotent_blockIndex_iff, singletons_unipotentSubgroup,
    ContinuousMulEquiv.apply_symm_apply]
  change (splitShear t).val.IsUpperTriangular ∧ ∀ i, (splitShear t).val i i = 1
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · intro i
    fin_cases i <;> rfl

/-- Translation by the upper shear leaves the simple-root height unchanged. -/
theorem splitHeight_shear (t : Adeles K) (x : A₀) : z ((e).symm (splitShear t) * x) = z x := by
  have hh := StandardConstantTerm.height_standardUnipotent_mul hK (𝓕).connectedReductive
    (𝓕).maximalSplit (𝓕).generic (Set.empty_subset _) (splitShear_mem_standardUnipotent t) x
  simp only [splitHeight,cutoffCoordinate,ArthurTruncation.height,hh]

/-- The translated height is constant on each coset of the Jordan centralizer. -/
theorem translatedHeight_jordanCentralizer (b : A₀) {y : H} (hy : y ∈ jordanCentralizer K) (g : H) :
    z (translatedBase K b (y * g)) = z (translatedBase K b g) := by
  rw [translatedBase_mul]
  obtain ⟨u,hu⟩ := (show y.val ∈ jordanCoordinates.range from hy)
  have he : y.val = diagonalMatrixUnits (Adeles K) (fun _ : Fin 2 => u.1) * splitShear u.2.toAdd := by
    rw [← hu]
    rfl
  rw [he,map_mul,mul_assoc,cutoffCoordinate_diagonal,splitHeight_shear]
  simp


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
variable (hu : kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp
  (inl C.datum.cocycle)) C.ε U)
local notation "p" => kpSplitCentreQuotientProjection C.datum (Nat.succ_ne_zero 1)
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap C.datum C.levels C.proj (Nat.succ_ne_zero 1)
local notation "P₀" => kpNumberFieldAdelicProjection C.datum

variable (C U) in
/-- Eigenvalues of Jordan classes on the covering support whose rational lifts are good. -/
def goodJordanIndices : Finset Kˣ :=
  (jordanIndices (coveringClasses C U)).filter fun a =>
    IsGoodCoverElement P₀ (C.rationalLift (jordanElement a))

include hν hu

theorem eventually_coveringJordanClass_bad (a : Kˣ)
    (hb : ¬ IsGoodCoverElement P₀ (C.rationalLift (jordanElement a))) :
    ∀ᶠ r : ℝ in atTop, coveringClassPeriod C U (J b r) (jordanClass a) = 0 := by
  have hA := U.hasCompactSupport.image (hop).continuous
  obtain ⟨t,w,hw,he⟩ := exists_badLiftTranslation C (jordanElement a) hb U hu
  have ht : t.val ∈ jordanCentralizer K := (twistedCentralizer_jordanElement K a) ▸ t.property
  have hh : t.val⁻¹ * R (jordanElement a) * t.val = R (jordanElement a) := t.property
  have hd := SetLike.isDiscrete_iff_discreteTopology.mpr (kpTraceNormOneRational_discrete K 2)
  filter_upwards [eventually_jordan_window K hK hρ b a hA] with r hr
  refine projectedClassPeriod_zero_of_translation («Z» := Z (R (jordanElement a))) hop
    C.periodProjection_central kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
    (coverRational_projection C) hd hν (jordanElement a) (fun _ => Iff.rfl) U
    (isCompact_splitQuotientCutoff K hK hρ b r) (a := t.val) ?_ hw ?_ ?_
  · intro l
    apply jordanCentralizer_commute K ht
    rw [← twistedCentralizer_jordanElement K a]
    exact l.property.2
  · intro g
    simpa only [coverConjugatorTest,Function.comp_apply,Subgroup.coe_one, one_pow,one_mul] using he 1 g
  · intro g hg
    have hg' : (t.val * g)⁻¹ * R (jordanElement a) * (t.val * g) ∈ (p) '' tsupport U := by
      rw [mul_inv_rev,mul_assoc g⁻¹,mul_assoc g⁻¹,← mul_assoc (t.val⁻¹ * R (jordanElement a)),hh,← mul_assoc]
      exact hg
    rw [hr _ hg', hr _ hg, translatedHeight_jordanCentralizer hK hρ b ht]

/-- Only good lifts contribute to the covering Jordan sum for large cutoffs. -/
theorem eventually_coverJordanPeriod_eq_good :
    ∀ᶠ r : ℝ in atTop, coverJordanPeriod C U (J b r) =
      ∑ a ∈ goodJordanIndices C U,
        coveringClassPeriod C U (J b r) (jordanClass a) := by
  let L := jordanIndices (coveringClasses C U)
  let B := fun a : Kˣ => IsGoodCoverElement P₀ (C.rationalLift (jordanElement a))
  have he : ∀ᶠ r : ℝ in atTop, ∀ a ∈ L, ¬ B a → coveringClassPeriod C U (J b r) (jordanClass a) = 0 := by
    refine (eventually_all_finset L).mpr fun a _ => ?_
    by_cases h : B a
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    filter_upwards [eventually_coveringJordanClass_bad hK hρ b hν hu a h] with r hr using fun _ => hr
  filter_upwards [he] with r hr
  exact (Finset.sum_subset (Finset.filter_subset B L) fun a ha hn =>
    hr a ha fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩)).symm

end Langlands.KazhdanPatterson.RankTwoMoments

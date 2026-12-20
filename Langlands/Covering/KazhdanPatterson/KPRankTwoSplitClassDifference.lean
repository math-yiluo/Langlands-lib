import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitClassPeriod
import Langlands.Covering.KazhdanPatterson.KPRankTwoPowerOrbitExtension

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
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "D" => C.datum
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Q" => fun x : X => LeftQuotient (Z (R x))
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K

open Filter
open scoped CompactlySupported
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

variable (C) in
/-- The ordinary period of a split class minus the covering period of its power,
with both periods taken over the same window. -/
def splitClassDifference (F : C_c(↥H, ℂ)) (U : C_c(M, ℂ))
    (A : Set (LeftQuotient Δ)) (s : RegularSplitPair K) : ℂ :=
  splitClassPeriod K ν₀ F A s - coveringClassPeriod C U A (ConjClasses.mk (δ s.val ^ n))

variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]

omit [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α] in
/-- On a regular power orbit, matching implies equality of the two unweighted
orbital integrals with the same root centralizer measure. -/
theorem SplitPowerComparison.integral_eq {x : X} {hx : IsRegularSemisimple (x ^ n)}
    {S : Finset (FinitePlace K)} (hc : SplitPowerComparison α T a f u F U x hx S)
    {μ₀ : Measure ((Q) x)} (e : OrbitEvaluationData S x μ₀) :
    (∫ q, twistedOrbitFunction (MonoidHom.id _) (R x) F q ∂μ₀) =
      ∫ q, twistedOrbitFunction (MonoidHom.id _) (R x) (powerOrbitExtension C x hx U) q ∂μ₀ := by
  unfold SplitPowerComparison JointPowerComparison at hc
  have hp := Finset.prod_congr (s₁ := Finset.univ) rfl fun w : S => fun _ =>
    hc.finite_eq w.val w.property (e.ρ w) (e.finite w)
  rw [powerOrbitExtension_spec, e.eval _ hc.regular hc.support _ _ _ hc.linear,
    e.eval _ hc.regular' hc.support' _ _ _ hc.cover, hp, hc.infinite_eq e.ν e.infinite]

variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "η₀" => fun s => (splitDiagonalMeasures K m s).orbital

/-- For every sufficiently large finite selection, the difference stabilizes to
the negative sum of the products with one weighted local difference. -/
theorem splitClassPeriod_difference (hν : IsCompatible Δ μN Measure.count ν₀)
    (b : AdelicGroupPoints K GLG) (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (s : RegularSplitPair K)
    (hx : IsRegularSemisimple (δ s.val ^ n)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S, S₀ ⊆ S →
      ∀ (e : OrbitEvaluationData S (δ s.val) ((η₀) s)), ∀ᶠ r : ℝ in atTop,
        splitClassDifference C F U (J b r) s = -(splitDegreeFactor K m.rational : ℂ) *
          ∑ i : I ⊕ S, splitOrbitProduct α T a f u (δ s.val) hx e
            (fun w => localOrbitWeight K hK hρ hmax b w s) i := by
  let E := powerOrbitExtension C (δ s.val) hx U
  obtain ⟨S₁,h₁⟩ := splitClassPeriod_affine K hK hρ hmax m hν b F
  obtain ⟨S₂,h₂⟩ := splitClassPeriod_affine K hK hρ hmax m hν b E
  obtain ⟨S₃,h₃⟩ := splitPowerComparison_of_pair α h hT (δ s.val) hx
  obtain ⟨S₄,h₄⟩ := orbitWeightDifference_eq_splitOrbitProduct α hK hρ hmax h hT s hx
  refine ⟨(S₁ ∪ S₂) ∪ (S₃ ∪ S₄),fun S hS e => ?_⟩
  simp only [Finset.union_subset_iff] at hS
  have h0 : splitOrbitIntegral K m.orbital F s = splitOrbitIntegral K m.orbital E s := by
    rw [← splitDiagonalMeasures_integral K m s F, ← splitDiagonalMeasures_integral K m s E]
    exact SplitPowerComparison.integral_eq α (h₃ S hS.2.1) e
  have hw (i : I ⊕ S) : W b m.orbital F (kpJointPlaces S i).swap s -
      W b m.orbital E (kpJointPlaces S i).swap s =
      splitOrbitProduct α T a f u (δ s.val) hx e (fun w => localOrbitWeight K hK hρ hmax b w s) i := by
    rw [← splitDiagonalMeasures_integral_weight K m hK hρ hmax s F b (kpJointPlaces S i),
      ← splitDiagonalMeasures_integral_weight K m hK hρ hmax s E b (kpJointPlaces S i)]
    unfold E
    rw [powerOrbitExtension_spec]
    exact h₄ S hS.2.2 e b i
  filter_upwards [h₁ S hS.1.1 s, h₂ S hS.1.2 s] with r hF hE
  have hc : coveringClassPeriod C U (J b r) (ConjClasses.mk (δ s.val ^ n)) =
      splitClassPeriod K ν₀ E (J b r) s := coveringClassPeriod_eq_ordinary C (δ s.val) hx U _
  unfold splitClassDifference
  rw [hc, hF, hE, h0, ← Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hw i),
    Finset.sum_sub_distrib]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments

import Langlands.Covering.KazhdanPatterson.KPJointArchAbelTorus
import Langlands.Covering.KazhdanPatterson.KPJointSplitPowerProper

/-! # Archimedean weighted tests on the diagonal torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration
open scoped _root_.Topology
open _root_.MeasureTheory.Measure Metric
variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "A" => Adeles F
local notation "L" => InfiniteCompletion F w
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (InfiniteCompletion F w) :=
  infiniteCompletion_secondCountableTopology F w
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable (ρ : Measure (Adeles F)) [IsAddHaarMeasure ρ]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "T" => ordinaryDiagonal F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "K₀" => jordanCompact F
local notation "Y" => A × (↥K₀)
local notation "R" => rationalDiagonal F
variable (b : AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
local notation "J" => archTorusWeight F w hK hρ b
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (↥K₀) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : CompactSpace (↥K₀) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne F 2)] (κ : Measure (↥(jordanCompact F)))
    [IsFiniteMeasure κ]
private local instance : SecondCountableTopology (↥K₀) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (↥K₀) := inferInstanceAs (BorelSpace {x : N // x ∈ K₀})
private local instance : SecondCountableTopology (↥T) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
local notation "μ₀" => ρ.prod κ
open scoped CompactlySupported
private local instance : T2Space (↥T) := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : R1Space (↥T) := T2Space.r1Space
private local instance : R1Space (Y) := T2Space.r1Space
private local instance : R1Space ((↥T) × Y) := T2Space.r1Space
local notation "E" => fun z => (Real.exp (diagonalDegree F z) : ℂ)

section Families
variable (a : (↥(ordinaryDiagonal F)) → Adeles F × (↥(jordanCompact F)) → ℂ)
    (ha : Continuous (Function.uncurry a))
    (hc : HasCompactSupport (Function.uncurry a))

omit [MeasurableSpace (N)] [BorelSpace (N)] [SecondCountableTopology (N)] in
private theorem hasCompactSupport_weightedFamily (z : T) (hc₀ : HasCompactSupport (Function.uncurry a)) :
    HasCompactSupport (a z) :=
  HasCompactSupport.of_support_subset_isCompact (hc₀.isCompact.image continuous_snd) fun p hp =>
    ⟨(z,p),subset_tsupport _ hp,rfl⟩

include ha hc in
theorem integrable_archAbelFamily (z y : T) :
    Integrable (fun p => J y p * a z p) (μ₀) := by
  have ht : Continuous (a z) := ha.comp (continuous_const.prodMk continuous_id)
  exact integrable_archTorusWeight F w ρ addHaar hK hρ b κ y ht (hasCompactSupport_weightedFamily F a z hc)

/-- Integrate a compact family against the weight of a continuous torus
argument, with the degree factor used for normalized translations. -/
def archAbelFamily (y : (↥T) → (↥T)) (hy : Continuous y) : C_c(↥T, ℂ) where
  toFun z := E z * ∫ p, J (y z) p * a z p ∂(μ₀)
  continuous_toFun := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_diagonalDegree F))).mul
      (continuous_archTorusWeight_integral F w ρ addHaar hK hρ b κ hy ha hc)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst) fun z hz => ?_
    by_contra hn
    have he (p : Y) : a z p = 0 := of_not_not fun h => hn ⟨(z,p),subset_tsupport _ h,rfl⟩
    apply hz
    simp [he]

end Families

omit [MeasurableSpace (N)] [BorelSpace (N)] [SecondCountableTopology (N)] in
theorem hasCompactSupport_splitAbelKernel (u : C_c(↥N, ℂ)) :
    HasCompactSupport (Function.uncurry (splitAbelKernel F u)) := by
  obtain ⟨S,hS,Q,hQ,hu⟩ := compact_splitAbelKernel F u
  exact HasCompactSupport.of_support_subset_isCompact (hS.prod hQ) fun p hp => hu _ _ hp

/-- The weighted, degree-normalized ordinary test. -/
def ordinaryArchAbelTest (u : C_c(↥N, ℂ)) : C_c(↥T, ℂ) :=
  archAbelFamily F w ρ hK hρ b κ (splitAbelKernel F u) (continuous_splitAbelKernel F u)
    (hasCompactSupport_splitAbelKernel F u) id continuous_id

theorem integrable_ordinaryArchAbelTest (u : C_c(↥N, ℂ)) (z : T) :
    Integrable (fun p => J z p * splitAbelKernel F u z p) (μ₀) :=
  integrable_archAbelFamily F w ρ hK hρ b κ (splitAbelKernel F u) (continuous_splitAbelKernel F u)
    (hasCompactSupport_splitAbelKernel F u) z z

open KTheory
attribute [local instance] trivialCoefficientAction
variable {F} {n : ℕ} [NeZero n] {hζ : (primitiveRoots n F).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "Q" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
private local instance (i : KTheory.NumberFieldPlace F) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace F) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

omit [MeasurableSpace (N)] [BorelSpace (N)] [SecondCountableTopology (N)] in
theorem hasCompactSupport_splitCoverAbelKernel (u : C_c(Q, ℂ)) :
    HasCompactSupport (Function.uncurry (splitCoverAbelKernel C u)) := by
  obtain ⟨S,hS,B,hB,hu⟩ := compact_splitCoverAbelKernel C u
  exact HasCompactSupport.of_support_subset_isCompact (hS.prod hB) fun p hp => hu _ _ hp

/-- The covering kernel is indexed by a root. The relative difference in
the weight is computed on its power. -/
def coverArchAbelTest (u : C_c(Q, ℂ)) : C_c(↥T, ℂ) :=
  archAbelFamily F w ρ hK hρ b κ (splitCoverAbelKernel C u) (continuous_splitCoverAbelKernel C u)
    (hasCompactSupport_splitCoverAbelKernel C u) (fun z => z ^ n) (continuous_id.pow n)

theorem integrable_coverArchAbelTest (u : C_c(Q, ℂ)) (z : T) :
    Integrable (fun p => J (z ^ n) p * splitCoverAbelKernel C u z p) (μ₀) :=
  integrable_archAbelFamily F w ρ hK hρ b κ (splitCoverAbelKernel C u) (continuous_splitCoverAbelKernel C u)
    (hasCompactSupport_splitCoverAbelKernel C u) z (z ^ n)

/-- The signed difference of the two archimedean weighted tests. -/
def archAbelDifference (u : C_c(↥N, ℂ)) (r : C_c(Q, ℂ)) : C_c(↥T, ℂ) :=
  (n : ℂ) • ordinaryArchAbelTest F w ρ hK hρ b κ u - coverArchAbelTest w ρ hK hρ b κ C r

theorem archAbelDifference_rational (u : C_c(↥N, ℂ)) (r : C_c(Q, ℂ)) (t : Fin 2 → Fˣ) :
    archAbelDifference w ρ hK hρ b κ C u r (R t) =
      n * (∫ p, J (R t) p * splitAbelKernel F u (R t) p ∂(μ₀)) -
        ∫ p, J (R (t ^ n)) p * splitCoverAbelKernel C r (R t) p ∂(μ₀) := by
  change (n : ℂ) * (E (R t) * (∫ p, J (R t) p * splitAbelKernel F u (R t) p ∂(μ₀))) -
    E (R t) * (∫ p, J ((R t) ^ n) p * splitCoverAbelKernel C r (R t) p ∂(μ₀)) = _
  simp only [diagonalDegree_rational F (rationalDiagonal_mem F t),Real.exp_zero,Complex.ofReal_one,
    one_mul,rationalDiagonal_pow]

end Langlands.KazhdanPatterson.RankTwoMoments

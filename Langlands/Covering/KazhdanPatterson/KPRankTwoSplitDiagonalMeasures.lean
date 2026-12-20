import Langlands.Covering.KazhdanPatterson.KPRankTwoJointHeightDifference
import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodKernel

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Set Filter
open scoped CategoryTheory.MonObj NNReal Classical CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.BaseChange
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Transport
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A]
  [BorelSpace A] (Γ Z : Subgroup A) (μN : Measure A)

/-- Compatible measures for one fixed centralizer shared by several rational classes. -/
structure CommonCentralizerMeasures where
  centralizer : Measure Z
  rightInvariant : centralizer.IsMulRightInvariant
  finiteOnCompacts : IsFiniteMeasureOnCompacts centralizer
  openPos : centralizer.IsOpenPosMeasure
  orbital : Measure (LeftQuotient Z)
  rational : Measure (LeftQuotient (Γ.subgroupOf Z))
  orbital_compatible : IsCompatible Z μN centralizer orbital
  rational_compatible : IsCompatible (Γ.subgroupOf Z) centralizer Measure.count rational

variable {Γ Z μN} {a : A}
local notation "C" => twistedCentralizer (MonoidHom.id A)

private def toCommon (m : TwistedGeometricMeasures Γ (MonoidHom.id _) a μN) :
    CommonCentralizerMeasures Γ (C a) μN :=
  ⟨m.centralizer,m.rightInvariant,m.finiteOnCompacts,m.openPos,m.orbital,m.rational,
    m.orbital_compatible,m.rational_compatible⟩

/-- Transport the fixed measures to any element with this centralizer. -/
def CommonCentralizerMeasures.atElement (m : CommonCentralizerMeasures Γ Z μN)
    (h : C a = Z) : TwistedGeometricMeasures Γ (MonoidHom.id _) a μN := by
  subst Z
  exact ⟨m.centralizer,m.rightInvariant,m.finiteOnCompacts,m.openPos,m.orbital,m.rational,
    m.orbital_compatible,m.rational_compatible⟩

theorem CommonCentralizerMeasures.integral_atElement (m : CommonCentralizerMeasures Γ Z μN)
    (h : C a = Z) {f : LeftQuotient (C a) → ℂ} {u : LeftQuotient Z → ℂ}
    (hu : ∀ g : A, f (Quotient.mk _ g) = u (Quotient.mk _ g)) :
    (∫ q, f q ∂(m.atElement h).orbital) = ∫ q, u q ∂m.orbital := by
  subst Z
  have : f = u := by
    funext q
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    exact hu g
  rw [this]
  rfl

end Transport

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
variable (F : Type) [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "H" => AdelicGroupPoints F G
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "σ" => kpTraceNormOneEmbedding F 2
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) F
local notation "P" => RegularSplitPair F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]
  {μN : Measure (AdelicGL.determinantNormOne F 2)}

/-- The orbital and rational quotient measures may be fixed once for all split pairs. -/
theorem nonempty_splitDiagonalMeasures [LocallyCompactSpace N] [SecondCountableTopology N]
    (μN : Measure (N)) [μN.IsHaarMeasure] [μN.IsMulRightInvariant] :
    Nonempty (CommonCentralizerMeasures Δ Z μN) := by
  let s : Fin 2 → Fˣ := ![1,-1]
  have hs : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [s,Units.ext_iff] at hij)
  have hc := centralizer_rationalDiagonal F s hs
  rw [← hc]
  obtain ⟨m⟩ := nonempty_twistedGeometricMeasures_of_commutative (μG := μN) (Γ := Δ)
    (θ := MonoidHom.id _) (δ := σ (δ₀ s)) (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
    continuous_id (by rw [hc]; exact ordinaryDiagonal_commute F)
  exact ⟨toCommon m⟩

variable (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational F 2) (ordinaryDiagonal F) μN)

/-- The common normalization on the regular split orbit indexed by `s`. -/
def splitDiagonalMeasures (s : P) : TwistedGeometricMeasures Δ (MonoidHom.id _) (σ (δ₀ s.val)) μN :=
  m.atElement (centralizer_rationalDiagonal F s.val s.property)

local notation "D" => splitDiagonalMeasures F m

theorem splitDiagonalMeasures_integral (s : P) (u : C_c(↥N, ℂ)) :
    (∫ q, twistedOrbitFunction (MonoidHom.id _) (σ (δ₀ s.val)) u q ∂(D s).orbital) =
      splitOrbitIntegral F m.orbital u s :=
  m.integral_atElement (centralizer_rationalDiagonal F s.val s.property)
    (u := splitOrbitTest F s.val u) (fun _ => rfl)

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)

theorem splitDiagonalMeasures_integral_weight (s : P) (u : C_c(↥N, ℂ)) (t : H)
    (v : KTheory.NumberFieldPlace F) :
    (∫ q, (linearOrbitWeight F hK hρ hmax t v s q : ℂ) *
      twistedOrbitFunction (MonoidHom.id _) (σ (δ₀ s.val)) u q ∂(D s).orbital) =
      placeSplitOrbitIntegral F hK hρ hmax t m.orbital u v.swap s := by
  unfold placeSplitOrbitIntegral
  exact m.integral_atElement (centralizer_rationalDiagonal F s.val s.property) (fun _ => rfl)

end Langlands.KazhdanPatterson.RankTwoMoments

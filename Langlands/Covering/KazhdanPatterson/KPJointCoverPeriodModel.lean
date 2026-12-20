import Langlands.Covering.KazhdanPatterson.KPJointCoverPeriod
import Langlands.Covering.KazhdanPatterson.KPJointPeriodRows
import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient
import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Analysis.Local.QuotientMass

/-! # A common quotient realization of covering periods -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero r
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ

/-- A compatible quotient measure and a unitary equivalence with the given
right regular representation, independent of the test function. -/
structure CoverPeriodModel (β : Measure M) where
  volume : Measure X
  compatible : IsCompatible Γ β Measure.count volume
  unitary : Lp ℂ 2 volume ≃ₗᵢ[ℂ] H
  intertwines : ∀ g v, unitary (quotientRightRegular Γ volume compatible.right_invariant g v) =
    R g (unitary v)


theorem exists_coverPeriodModel [IsFiniteMeasure δ] (hne : δ ≠ 0)
    (β : Measure M) [β.IsHaarMeasure] [β.IsMulRightInvariant] :
    Nonempty (C.CoverPeriodModel hδ β) := by
  obtain ⟨τ,hτ,U,hU⟩ := exists_kpSplitCentreQuotient_intertwiner D σ C.levels δ hδ hne β
  exact ⟨⟨τ,hτ,U,hU⟩⟩

variable {C hδ}

namespace CoverPeriodModel
variable {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    (A : C.CoverPeriodModel hδ β)
local notation "U" => A.unitary
local notation "τ" => A.volume
local notation "diag" => twistedKernelDiagonal Γ (MonoidHom.id M) (fun _ h => h)

/-- Transport of a right convolution into the quotient realization. -/
theorem convolution [β.IsHaarMeasure] (f : C_c(M, ℂ)) {T : H →L[ℂ] H}
    (hT : ∀ v, T v = ∫ g, f g • R g v ∂β) :
    isometryConj (U).symm T = kpQuotientConvolution Γ β τ A.compatible f := by
  ext1 v
  change (U).symm (T (U v)) = _
  rw [hT, kpQuotientConvolution.apply]
  refine ((U).symm.toLinearIsometry.integral_comp_comm _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with g
  change (U).symm (f g • R g (U v)) = _
  rw [map_smul, ← A.intertwines, LinearIsometryEquiv.symm_apply_apply]

theorem diagonal [β.IsHaarMeasure] (f : C_c(M, ℂ)) {T : H →L[ℂ] H}
    (hT : ∀ v, T v = ∫ g, f g • R g v ∂β) :
    HasContinuousDiagonal (isometryConj (U).symm T) (diag f) := by
  rw [A.convolution f hT]
  exact kpQuotientConvolution.diagonal Γ β τ A.compatible f

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]

/-- Any continuous diagonal computed from a factorization of the transported
operator gives the same period, also after scaling the operator. -/
theorem integral (hβ : C.ProjectionMeasure (δ₀) β) (f : C_c(M, ℂ)) {T : H →L[ℂ] H}
    (hT : ∀ v, T v = ∫ g, f g • R g v ∂β) (z : ℂ) {a : X → ℂ}
    (ha : HasContinuousDiagonal (z • isometryConj (U).symm T) a) {B : Set Y} (hB : MeasurableSet B) :
    z * C.coveringPeriod f B = ∫ x in C.periodProjection ⁻¹' B, a x ∂τ := by
  have : β.IsHaarMeasure := hβ.1
  have : (τ).IsOpenPosMeasure := A.compatible.isOpenPosMeasure
  rw [ha.unique ((A.diagonal f hT).smul z), C.coveringPeriod_eq_preimage hβ A.compatible f hB,
    integral_const_mul]

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData

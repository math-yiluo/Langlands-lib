import Langlands.Covering.KazhdanPatterson.KPFixedCentreUnitFixed
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSummandWeight
import Langlands.Covering.KazhdanPatterson.KPLinearTestProduct

/-! # The cuspidal source action on the determinant norm one group -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula
open scoped Classical RestrictedProduct CompactlySupported
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K]
  {r : ℕ}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option quotPrecheck false
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "R" => kpTraceLinearAction K r
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "P" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
open scoped CompactlySupported
open private periodic_right from Langlands.Covering.KazhdanPatterson.KPTraceCentralRange
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open Langlands.ClassFieldTheory.Global.Artin TraceFormula.RestrictedTensor Langlands.UnitaryOccurrence
variable [CompactSpace (AdeleQuotient K)]
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
local notation "X" => cuspidalRealizationClosure K r S
private local instance : CompleteSpace X := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The action of determinant norm one matrices on the closure of the source. -/
def kpSourceAction : N →* (X →L[ℂ] X) :=
  (kpLinearClosureAction S hS).comp ((e).symm.toMonoidHom.comp (N).subtype)

namespace kpSourceAction
local notation "A" => kpSourceAction S hS

theorem norm (g : N) (x : X) : ‖A g x‖ = ‖x‖ := kpTraceLinearAction.norm g x.val

theorem continuous (x : X) : Continuous fun g => A g x :=
  (kpTraceLinearAction.continuous x.val).subtype_mk _

/-- On the rational centre the restricted action is the identity. -/
theorem rational [SecondCountableTopology N] [LocallyCompactSpace N]
    (z : Subgroup.center N) (hz : z.val ∈ Δ) (x : X) : A z.val x = x := by
  apply Subtype.ext
  change kpTraceLinearBoundedAction K r z.val x.val = x.val
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  let := kpTraceNormOneRational_discrete K (r+1)
  let : T2Space N := (normOneAdelicHomeomorph K (r+1)).toHomeomorph.symm.isEmbedding.t2Space
  let : MeasurableSpace (LeftQuotient Δ) := borel _
  have : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  have hν := (kpTraceLinearQuotientHomeomorph.compatible (K := K) (r := r)).right_invariant
  apply (kpTraceLinearUnitary K r).injective
  exact (kpTraceLinearUnitary.intertwine hν z.val x.val).trans (periodic_right _ hν z hz _)

variable (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

/-- The normalized insertion acts like the usual insertion at a finite place. -/
theorem single (g : GeneralLinear (r+1) Fv) (x : X) :
    A (P (RestrictedProduct.mulSingle J (.inl v) g)) x =
      kpLinearClosureAction S hS (kpLinearTestPlace v (adicComparison v).symm r g) x := by
  let a := Matrix.GeneralLinearGroup.map (adicComparison v).toRingHom g
  have he : kpTraceLinearCoordinate v a = g := by
    ext i j
    exact (adicComparison v).symm_apply_apply (g i j)
  have hsingle : P (RestrictedProduct.mulSingle J (.inl v) g) =
      ((d) ((e) (kpLinearPlaceMap K r v a))).2 := by
    rw [← he]
    exact congrArg (fun b => ((d) b).2) (kpTraceLinearCoordinate.single 1 v a)
  rw [hsingle]
  apply Subtype.ext
  change R ((d) ((e) (kpLinearPlaceMap K r v a))).2 x.val = _
  rw [kpTraceLinearAction.split, ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- Local occurrences of the ordinary component separate bounded operators
also for the normalized restricted product insertion. -/
theorem separates (b : FiniteCompletion K v ≃+* Fv) (hb : Continuous b)
    (hbK : ∀ x : K, b (algebraMap K (FiniteCompletion K v) x) = algebraMap K Fv x)
    {U : Type} [AddCommGroup U] [Module ℂ U] (π : Representation ℂ (GeneralLinear (r+1) Fv) U)
    (hi : IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map b.toRingHom))) :
    OccurrencesSeparate A ((P).comp (RestrictedProduct.mulSingleMonoidHom J (.inl v))) π := by
  have he : b = (adicComparison v).symm := by
    apply DFunLike.ext'
    refine (HeightOneSpectrum.denseRange_algebraMap K v).equalizer hb (continuous_adicComparison_symm v) ?_
    funext x
    exact (hbK x).trans ((adicComparison v).symm_apply_eq.mpr (adicComparison_algebraMap v x).symm).symm
  subst b
  intro T T' h
  apply kpLinearTestPlace_separates S hS v (adicComparison v).symm π hi T T'
  intro j hj
  apply h j
  intro g x
  exact (hj g x).trans (single S hS v g (j x)).symm

variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  {t : KPTraceCentralTest (adelicDeterminantNormOneRational K (r+1))}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}

/-- A cut on the ordinary automorphic space realizes its compressed trace
for the action on the source, with the same full test product. -/
theorem traceValue (hf : IsKPRestrictedTest J (kpTraceLinearRestriction (Nat.succ_ne_zero r) t.ω) f)
    (ht : KPTraceCoverData.IsLinearProduct t.full f) {T : H →L[ℂ] H} (hT : kpTraceLinearOperator t.cut T) :
    HasKPTraceValue P t A δ f (operatorTrace (kpLinearCompression K r T ⟨S,hS⟩)) := by
  refine ⟨t, kpLinearCompression K r T ⟨S,hS⟩, rfl, rfl,
    ht.quotient (Nat.succ_ne_zero r) t.continuous_char hf, ?_,
    (operatorTrace_orthogonalCompression_add X T hT.2.1).1, rfl⟩
  exact kpCut_orthogonalCompression (t := t) (dg := δ) (π := R) (T := T) («R» := A) hT.1
    (fun _ _ => rfl)

end kpSourceAction
end Langlands.KazhdanPatterson

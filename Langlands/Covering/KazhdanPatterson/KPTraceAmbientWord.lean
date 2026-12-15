import Langlands.Covering.KazhdanPatterson.KPTraceLinearWord

/-! # Linear Hecke words on the ambient automorphic space -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (FinitePlace K)}
local notation "I" => kpTraceLinearIndex r V
local notation "W" => {v // v ∉ V}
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
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option quotPrecheck false
local notation "Letter" => W × Fin (r + 2) × Bool
private local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

open HarmonicAnalysis
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "π" => canonicalL2BoundedRightAction hGL
local notation "P" => fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val
local notation "G" v:max => FiniteLocalGL K (r + 1) v
local notation "μ" v:max => sphericalHaar (padicField v) r

private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r

omit [CompactSpace (AdeleQuotient K)] in
private theorem place_cont (v : FinitePlace K) (x : H) :
    Continuous fun g => π (kpLinearPlaceMap K r v g) x := by
  have h := (continuous_canonicalL2RightAction_orbit hGL x).comp
    ((continuous_ofPlace K _ (.inr v)).comp (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous)
  let C := fun τ : TopologicalSpace (G v) =>
    @Continuous _ _ τ _ (fun g => π (kpLinearPlaceMap K r v g) x)
  exact (congrArg C (FiniteAdelicGL.localGL_topology_eq K v (r + 1))).mp h

/-- Standard spherical test, with the involution applied for an adjoint letter. -/
def kpTraceLinearLetter (z : Letter) : SchwartzBruhat (G z.1.val) :=
  let v := z.1.val
  let x := standardHeckeElement (padicField v) r z.2.1
  Hecke.HeckeAlgebra.toTestFunction _ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
    (μ v) (sphericalOpenSubgroup (padicField v) r) (sphericalOpenSubgroup_isCompact (padicField v) r)
    (if z.2.2 then star x else x))

/-- A standard letter integrated on the entire canonical automorphic space. -/
def kpTraceAmbientLetter (z : Letter) : H →L[ℂ] H :=
  RestrictedTensor.heckeOperator (μ z.1.val) π (kpLinearPlaceMap K r z.1.val)
    (norm_canonicalL2RightAction hGL) (place_cont z.1.val) (kpTraceLinearLetter z)

/-- Ordered product before compression to any cuspidal summand. -/
def kpTraceAmbientWord (l : List Letter) : H →L[ℂ] H := (l.map kpTraceAmbientLetter).prod

theorem kpTraceAmbientLetter.projection (z : Letter) (S : KPLinearIndex K r) (x : H) :
    (P S).orthogonalProjectionOnto (kpTraceAmbientLetter z x) =
      kpTraceLinearWord S [z] ((P S).orthogonalProjectionOnto x) := by
  let v := z.1.val
  let f := kpTraceLinearLetter z
  let j := kpLinearPlaceMap K r v
  let Q := P S
  let R := kpLinearClosureAction S.val S.property
  have hi := DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure
    K r S.val S.property
  have hi' : Integrable (fun g => f g • π (j g) x) (μ v) :=
    IsotypicTrace.testFunction_orbit_integrable ((π).comp j) (μ v) (place_cont v) f x
  simp only [kpTraceLinearWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  change Q.orthogonalProjectionOnto (∫ g, f g • π (j g) x ∂μ v) =
    ∫ g, f g • R (j g) (Q.orthogonalProjectionOnto x) ∂μ v
  rw [← Q.orthogonalProjectionOnto.integral_comp_comm hi']
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul]
  exact congrArg (fun y : Q => f g • y) (Subtype.ext
    (starProjection_map_comm (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL)
      (norm_canonicalL2RightAction hGL) hi.2.2.1 (j g) x))

omit [CompactSpace (AdeleQuotient K)] in
theorem kpTraceAmbientLetter.apply (z : Letter) (x : H) :
    kpTraceAmbientLetter z x = ∫ g, kpTraceLinearLetter z g •
      π (kpLinearPlaceMap K r z.1.val g) x ∂μ z.1.val := rfl

theorem kpTraceAmbientWord.projection (l : List Letter) (S : KPLinearIndex K r) (x : H) :
    (P S).orthogonalProjectionOnto (kpTraceAmbientWord l x) =
      kpTraceLinearWord S l ((P S).orthogonalProjectionOnto x) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have he : kpTraceLinearWord S (z :: l) = kpTraceLinearWord S [z] * kpTraceLinearWord S l := by
      simp only [kpTraceLinearWord,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one]
    rw [he,mul_apply_eq_comp,← ih]
    exact kpTraceAmbientLetter.projection z S (kpTraceAmbientWord l x)

theorem kpTraceAmbientWord.compression (l : List Letter) (B : H →L[ℂ] H) (S : KPLinearIndex K r) :
    kpLinearCompression K r (kpTraceAmbientWord l ∘L B) S =
      kpTraceLinearWord S l * kpLinearCompression K r B S := by
  ext1 x
  exact kpTraceAmbientWord.projection l S (B x)

theorem kpTraceLinearWordTrace.eq_tsum (l : List Letter) (B : H →L[ℂ] H)
    (d : KPLinearIndex K r → ℝ) (s : ℝ) :
    kpTraceLinearWordTrace B d s l = ∑' S : KPLinearIndex K r, if d S = s then
      operatorTrace (kpLinearCompression K r (kpTraceAmbientWord l ∘L B) S) else 0 := by
  simp only [kpTraceLinearWordTrace,kpTraceAmbientWord.compression]

theorem kpTraceLinearWordTrace.const (l : List Letter) (B : H →L[ℂ] H) (s : ℝ)
    (h : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L (kpTraceAmbientWord l ∘L B) ∘L
      (Cusp).subtypeL)) :
    kpTraceLinearWordTrace B (fun _ => s) s l = operatorTrace
      ((Cusp).orthogonalProjectionOnto ∘L (kpTraceAmbientWord l ∘L B) ∘L (Cusp).subtypeL) := by
  rw [kpTraceLinearWordTrace.eq_tsum]
  simp only [ite_true]
  exact (kpLinearCompression_hasSum K r _ h).2.tsum_eq

end Langlands.KazhdanPatterson

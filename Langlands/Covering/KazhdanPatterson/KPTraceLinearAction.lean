import Langlands.Covering.KazhdanPatterson.KPTraceAmbientWord
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicSplit
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalVector
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionProof

/-! # Canonical linear action in determinant norm coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
open private scalarSection positiveUnitRoot from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL

variable (K r) in
/-- The canonical right action restricted to the determinant norm one matrices. -/
def kpTraceLinearAction : Representation ℂ N H :=
  (π).comp ((e).symm.toMonoidHom.comp (N).subtype)

theorem kpTraceLinearAction.norm (g : N) (x : H) : ‖kpTraceLinearAction K r g x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hGL ((e).symm g.val) x

theorem kpTraceLinearAction.continuous (x : H) : Continuous fun g => kpTraceLinearAction K r g x :=
  (continuous_canonicalL2RightAction_orbit hGL x).comp ((e).symm.continuous.comp continuous_subtype_val)

theorem kpTraceLinearAction.split (g : A) (x : H) :
    kpTraceLinearAction K r ((d) g).2 x = π ((e).symm g) x := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r)).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply]
  let z : A := scalarSection t
  have hz : (e).symm z ∈ canonicalSubgroup K GLG := by
    apply (mem_splitCentre_iff K (r+1) (Nat.succ_pos r) _).mp
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ⟨PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * (r+1)) t),⟨_,rfl⟩,rfl⟩
  change π ((e).symm y.val) x = π ((e).symm (z * y.val)) x
  rw [map_mul,map_mul]
  exact (canonicalL2RightAction_of_central K r ((e).symm z)
    (fun b => (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center K GLG hz) b).symm)
    (Subgroup.mem_sup_left hz) _).symm

variable (n : ℕ) [NeZero n] (v : Global.FinitePlace K)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "G" => FiniteLocalGL K (r+1) v

/-- The change of finite completion used to insert a spherical test. -/
def kpTraceLinearCoordinate (g : G) : GeneralLinear (r+1) (KTheory.placeCompletion K (.inl v)) :=
  Matrix.GeneralLinearGroup.map (adicComparison v).symm.toRingHom g

theorem kpTraceLinearCoordinate.single (g : G) :
    Q (RestrictedProduct.mulSingle J (.inl v) (kpTraceLinearCoordinate v g)) =
      (e) (kpLinearPlaceMap K r v g) := by
  rw [kpLinearPlaceMap_adelic,ContinuousMulEquiv.apply_symm_apply]
  have hev (w : Global.FinitePlace K) (y : A) :
      kpAdelicGLEval (r+1) (.inl w) y = Matrix.GeneralLinearGroup.map (adicComparison w).symm.toRingHom
        (FiniteAdelicGL.localProjection K (r+1) w (AdelicGL.finite K (r+1) y)) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  apply kpAdelicGL_ext
  intro w
  rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  by_cases h : w = .inl v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,hev,AdelicGL.finite_ofFinite,
      FiniteAdelicGL.localProjection_localInclusion]
    rfl
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
  cases w with
  | inl w =>
    rw [hev,AdelicGL.finite_ofFinite,FiniteAdelicGL.localProjection_localInclusion_of_ne
      K (r+1) v w (fun eq => h (congrArg Sum.inl eq)),map_one]
    rfl
  | inr w =>
    rw [← map_one (kpAdelicGLEval (r+1) (.inr w))]
    apply Units.ext
    ext l m
    change AdelicGL.infinite K (r+1) 1 l m w = AdelicGL.infinite K (r+1)
      (AdelicGL.ofFinite K (r+1) (FiniteAdelicGL.localInclusion K (r+1) v g)) l m w
    rw [AdelicGL.infinite_ofFinite,map_one]

open KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup

theorem kpTraceLinearCoordinate.continuous :
    Continuous fun g : G => (e) (kpLinearPlaceMap K r v g) := by
  have h := (e).continuous.comp
    ((continuous_ofPlace K _ (.inr v)).comp (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous)
  let C := fun τ : TopologicalSpace G =>
    @Continuous _ _ τ _ (fun g => (e) (kpLinearPlaceMap K r v g))
  exact (congrArg C (FiniteAdelicGL.localGL_topology_eq K v (r + 1))).mp h

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPJointTailProjection
import Langlands.Covering.KazhdanPatterson.KPJointLinearCoordinates
import Langlands.Covering.KazhdanPatterson.KPJointLinearProduct
import Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed
import Langlands.Covering.KazhdanPatterson.KPLevelKernel

/-! # The ordinary spherical projection in product coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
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

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option quotPrecheck false
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open GeneralLinearGroupPoints ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain Langlands.ClassFieldTheory.Global.Artin
open NumberField hiding FinitePlace InfinitePlace
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField ambientSphericalComplete
variable (n : ℕ) [NeZero n] (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion
local notation "U" => kpJointTail J V
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "ι" => (adelicHomeomorph K 2).symm.toMonoidHom.comp (AdelicGL.ofFinite K 2)
local notation "A" => kpAmbientArchAction K 1
local notation "M" => RestrictedTensor.fixedSubspace ((A).comp (standardInfiniteCompact K (1 + 1)).subtype)

/-- Action of the outside integral levels on the ordinary automorphic Hilbert space. -/
def kpJointLinearTailAction : U →* H →L[ℂ] H :=
  ((R).comp ι).comp ((kpJointLinearMap n V).comp (MonoidHom.inl _ _))

local notation "τ" => kpJointLinearTailAction n V

omit [NeZero n] in
private theorem integral_image (w : W) (hw : (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (x : J (.inl w.val)) : Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom x.val ∈
      sphericalSubgroup (padicField w.val) 1 := by
  rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K w.val 1]
  apply (FiniteAdelicGL.mem_localIntegral K 2 w.val _).mpr
  have hJ : J (.inl w.val) = GeneralLinearGroup.integralSubgroup (Fin 2)
      (kpNumberFieldIntegralRings (.inl w.val)) := ite_eq_left hw
  have hx := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp (hJ.le x.property)
  have h (a : (HeightOneSpectrum.adicAbv K w.val).Completion)
      (ha : a ∈ kpNumberFieldIntegralRings (.inl w.val)) :
      adicComparison w.val a ∈ w.val.adicCompletionIntegers K :=
    (adicComparison_mem_integers_iff w.val a).mpr ((mem_kpNumberFieldIntegralRings_iff_norm w.val a).mp ha)
  exact ⟨fun i j => h _ (hx.1 i j),fun i j => h _ (hx.2 i j)⟩

theorem kpJointLinearTailAction.fixed
    (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpAmbientSphericalSpace K 1 V = kpJointTailSpace τ M := by
  have hc (x : H) : Continuous fun g => τ g x :=
    (continuous_canonicalL2RightAction_orbit hGL x).comp
      (((adelicHomeomorph K 2).symm.continuous.comp (AdelicGL.ofFinite K 2).continuous).comp
       ((proper_kpJointLinearMap n V hv).continuous.comp (continuous_id.prodMk continuous_const)))
  have he (x : H) (w : W) (u : J (.inl w.val)) : τ (Pi.mulSingle w u) x =
      R (kpLinearPlaceMap K 1 w.val (Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom u.val)) x :=
    congrArg (fun y => R y x) (kpJointLinearMap_tail_single n V w u)
  apply Submodule.ext
  intro x
  refine ⟨fun h => ⟨h.1, (kpJointTailFixed_iff (τ) x (hc x)).mpr ?_⟩, fun h => ⟨h.1,?_⟩⟩
  · intro w u
    rw [he]
    exact h.2 _ w.property _ (integral_image n V w (hv w) u)
  · intro v hV g hg
    let w : W := ⟨v,hV⟩
    have hu : kpTraceLinearCoordinate v g ∈ J (.inl v) := by
      rw [adelicTameLinearLevel,ite_eq_left (hv w)]
      exact kpTraceLinearCoordinate.integral v g hg
    let u : J (.inl w.val) := ⟨_,hu⟩
    have hg' : Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom u.val = g := by
      apply Units.ext
      refine Matrix.ext fun i j => ?_
      exact (adicComparison v).apply_symm_apply (g i j)
    exact (congrArg (fun z => R (kpLinearPlaceMap K 1 v z) x) hg'.symm).trans
      ((he x w u).symm.trans (h.2 (Pi.mulSingle w u)))

theorem kpJointLinearTailAction.comm (a : InfiniteAdelicGL K (1 + 1)) (g : U) :
    Commute (A a) (τ g) :=
  (((linearAssembly K 2).commute (kpJointLinearMap n V (g,1)) a).symm.map
    (adelicHomeomorph K 2).symm).map R

variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
    (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]

/-- Correlation compressed just at the standard infinite compact. -/
def kpJointArchSquare (φ : SmoothCompactKernel K (1 + 1)) : H →L[ℂ] H :=
  (M).starProjection * integratedKernel β A (kpAmbientArchAction_unitary K 1) (correlation β φ) *
    (M).starProjection

theorem kpAmbientArchSquare.tail
    (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (φ : SmoothCompactKernel K (1 + 1)) :
    kpAmbientArchSquare K 1 V β φ = fixedProjection τ * kpJointArchSquare β φ := by
  refine kpJointTailSpace.compression τ M (fun _ => norm_canonicalL2RightAction hGL _) ?_ _
    (kpIntegratedKernel_commute β A (kpAmbientArchAction_unitary K 1) (correlation β φ) τ
      (kpJointLinearTailAction.comm n V)) _ (kpJointLinearTailAction.fixed n V hv)
  intro g x hx k
  exact (DFunLike.congr_fun (kpJointLinearTailAction.comm n V k.val g).eq x).trans
    (congrArg (τ g) (hx k))

end Langlands.KazhdanPatterson

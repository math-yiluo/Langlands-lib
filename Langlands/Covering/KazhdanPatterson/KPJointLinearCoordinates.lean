import Langlands.Covering.KazhdanPatterson.KPJointCoverCoordinates
import Langlands.Covering.KazhdanPatterson.KPTraceLinearAction
import Langlands.Covering.KazhdanPatterson.KPLinearTestProduct

/-! # Product coordinates for the ordinary finite adelic group -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global KTheory TraceFormula CompletionPadic Langlands.ClassFieldTheory.Global.Artin
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open scoped Classical RestrictedProduct
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] (n : ℕ) [NeZero n] (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion
local notation "U" => kpJointTail J V
local notation "G" => (∀ v : V, L v.val)
local notation "e" => fun v : V => MulEquiv.refl (L v.val)
local notation "q" => kpJointCoordinates J V e
local notation "Y" => FiniteAdelicGL K 2
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n 2
local notation "ι" => AdelicGL.ofFinite K 2

/-- The ordinary finite matrix obtained by adjoining the outside integral levels. -/
def kpJointLinearMap : U × G →* Y :=
  (AdelicGL.finite K 2).toMonoidHom.comp ((Q).toMonoidHom.comp q)

theorem kpJointLinearMap_ofFinite (z : U × G) :
    ι (kpJointLinearMap n V z) = Q (q z) := by
  have hi : AdelicGL.infinite K 2 (Q (q z)) = 1 := by
    rw [← map_one (AdelicGL.infinite K 2)]
    apply Units.ext
    ext i j
    funext w
    have h : kpAdelicGLEval 2 (.inr w) (Q (q z)) = kpAdelicGLEval 2 (.inr w) 1 := by
      rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph, map_one]
      rfl
    exact congrArg (fun x => x.val i j) h
  change AdelicGL.pair K 2 1 (AdelicGL.finite K 2 (Q (q z))) = _
  rw [← hi, AdelicGL.pair_projections]

theorem kpJointLinearMap_range (b : Y) : b ∈ (kpJointLinearMap n V).range ↔
    ∀ w : W, kpAdelicGLEval 2 (.inl w.val) (ι b) ∈ J (.inl w.val) := by
  constructor
  · rintro ⟨z,rfl⟩ w
    rw [kpJointLinearMap_ofFinite, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph,
      kpJointCoordinates.outside _ _ _ _ w]
    exact (z.1 w).property
  · intro h
    let x := (Q).symm (ι b)
    have ho (v : FinitePlace K) (hv : v ∉ V) : x (.inl v) ∈ J (.inl v) := h ⟨v,hv⟩
    obtain ⟨z,hz⟩ := kpJointCoordinates.exists_apply J V e x ho
    have he : q z = x := by
      apply RestrictedProduct.ext
      rintro (v|w)
      · exact hz v
      · change 1 = (Q).symm (ι b) (.inr w)
        rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, ← map_one (kpAdelicGLEval 2 (.inr w))]
        apply Units.ext
        ext i j
        change AdelicGL.infinite K 2 1 i j w = AdelicGL.infinite K 2 (ι b) i j w
        rw [AdelicGL.infinite_ofFinite,map_one]
    refine ⟨z,?_⟩
    change AdelicGL.finite K 2 (Q (q z)) = _
    rw [he,show Q x = ι b from (Q).apply_symm_apply _,AdelicGL.finite_ofFinite]

omit [NeZero n] in
theorem compact_kpJointLinearTail (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    CompactSpace U := by
  let : ∀ w : W, CompactSpace (J (.inl w.val)) := fun w => by
    have : T2Space (KTheory.placeCompletion K (.inl w.val)) :=
      inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K w.val).Completion)
    rw [adelicTameLinearLevel, ite_eq_left (hv w)]
    exact isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _
      (isCompact_kpNumberFieldIntegralRings_inl w.val))
  infer_instance

theorem isOpen_kpJointLinearMap (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    IsOpen ((kpJointLinearMap n V).range : Set Y) := by
  convert (isOpen_kpJointOutside V hv).preimage ((Q).symm.continuous.comp (ι).continuous) using 1
  exact Set.ext fun b => kpJointLinearMap_range n V b

theorem proper_kpJointLinearMap (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    IsProperMap (kpJointLinearMap n V) := by
  let := compact_kpJointLinearTail n V hv
  have := finiteAdelicGL_t2Space K 2
  have hq : Continuous (kpJointLinearMap n V) :=
    (AdelicGL.finite K 2).continuous.comp ((Q).continuous.comp
      (kpJointCoordinates.continuous J V e (fun _ => continuous_id)))
  refine kpJointOpenProduct.proper_of_coordinates hq (fun _ => id) (fun _ => isProperMap_id)
    (fun v b => (Q).symm (ι b) (.inl v.val)) (fun v =>
      (RestrictedProduct.continuous_eval _).comp ((Q).symm.continuous.comp (ι).continuous)) ?_
  intro z v
  rw [kpJointLinearMap_ofFinite,ContinuousMulEquiv.symm_apply_apply,kpJointCoordinates.inside _ _ _ _ v]
  rfl

/-- Coordinates for the ordinary open subgroup integral away from the selected places. -/
def kpJointLinearCoordinates (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpJointOpenProduct U G Y :=
  ⟨kpJointLinearMap n V, proper_kpJointLinearMap n V hv, isOpen_kpJointLinearMap n V hv⟩

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj
private local instance (K : Type) [Field K] (r : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of K)
private local instance (K : Type) [Field K] (r : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin r) (CommRingCat.of K)

local notation "E" => adelicHomeomorph K 2

theorem kpJointLinearMap_single (v : V) (x : L v.val)
    (b : FiniteCompletion K v.val ≃+* (HeightOneSpectrum.adicAbv K v.val).Completion)
    (hb : Continuous b) (hbK : ∀ t : K, b (algebraMap K _ t) = algebraMap K _ t) :
    (E).symm (ι (kpJointLinearMap n V (1,Pi.mulSingle v x))) = kpLinearTestPlace v.val b 1 x := by
  have he : b = (adicComparison v.val).symm := by
    apply DFunLike.ext'
    refine (HeightOneSpectrum.denseRange_algebraMap K v.val).equalizer hb (continuous_adicComparison_symm v.val) ?_
    funext t
    exact (hbK t).trans ((adicComparison v.val).symm_apply_eq.mpr (adicComparison_algebraMap v.val t).symm).symm
  subst b
  let a := Matrix.GeneralLinearGroup.map (adicComparison v.val).toRingHom x
  have ha : kpTraceLinearCoordinate (r := 1) v.val a = x := by
    ext i j
    exact (adicComparison v.val).symm_apply_apply (x i j)
  rw [kpJointLinearMap_ofFinite,kpJointCoordinates.single]
  change (E).symm (Q (RestrictedProduct.mulSingle J (.inl v.val) x)) = _
  rw [← ha,kpTraceLinearCoordinate.single,
    ContinuousMulEquiv.symm_apply_apply, ha]
  rfl

theorem kpJointLinearMap_tail_single (w : W) (x : J (.inl w.val)) :
    (E).symm (ι (kpJointLinearMap n V (Pi.mulSingle w x,1))) =
      kpLinearPlaceMap K 1 w.val (Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom x.val) := by
  let a := Matrix.GeneralLinearGroup.map (adicComparison w.val).toRingHom x.val
  have ha : kpTraceLinearCoordinate (r := 1) w.val a = x.val := by
    ext i j
    exact (adicComparison w.val).symm_apply_apply (x.val i j)
  rw [kpJointLinearMap_ofFinite,kpJointCoordinates.tail_single,← ha,kpTraceLinearCoordinate.single,
    ContinuousMulEquiv.symm_apply_apply, ha]

end Langlands.KazhdanPatterson

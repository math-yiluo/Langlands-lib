import Langlands.Covering.KazhdanPatterson.KPTraceRealCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteScalarCharacters
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist

/-! # Positive central elements of a real arithmetic double cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory NumberField WeilHilbertSymbol GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "T" => (C.datum.localCocycle w)
local notation "E" => (NormalizedTwoCocycle.Extension T)
local notation "Z" => (Subgroup.center E)
local notation "Q" => (kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ w)
local notation "e" => (kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w)

/-- Scalar square map into the linear group. -/
def archScalarSquare (v : NumberField.InfinitePlace K) (r : ℕ) :
    (placeCompletion K (.inr v))ˣ →* GeneralLinear (r+1) (placeCompletion K (.inr v)) :=
  (scalar (n := r+1)).comp (powMonoidHom 2)

variable (v) in
/-- Project the centre of the arithmetic cover into the linear group. -/
def archCentreProj : Z →* L :=
  (projection T).comp (Subgroup.center E).subtype

theorem projection_kpInfiniteScalarLift (a : Fˣ) :
    projection T (C.kpInfiniteScalarLift v a) = archScalarSquare v r a := by
  have h := kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs w
    ((e).symm (scalarPowerLift Q 2 a))
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

variable (v) in
theorem finite_ker_archCentreProj :
    Set.Finite ((C.archCentreProj v).ker : Set Z) := by
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  refine (Set.finite_range (inl T)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  change z.val ∈ (inl T).range
  rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
  exact hz

variable (v r) in
theorem finite_ker_archScalarSquare :
    Set.Finite ((archScalarSquare v r).ker : Set Fˣ) := by
  have hf : Set.Finite (rootsOfUnity 2 F : Set Fˣ) :=
    Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity 2 F))
  refine hf.subset fun a ha => (mem_rootsOfUnity _ _).mpr ?_
  apply (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).injective
  rw [map_one]
  exact Subtype.ext (MonoidHom.mem_ker.mp ha)

include hv in
theorem real_pos_iff_square (a : Fˣ) :
    0 < realPlaceRingEquiv hv (a : F) ↔ ∃ b : Fˣ, b ^ 2 = a := by
  let φ := Units.mapEquiv (realPlaceRingEquiv hv).toMulEquiv
  change 0 < (φ a : ℝ) ↔ _
  constructor
  · intro h
    let u : ℝˣ := Units.mk0 _ (Real.sqrt_pos.mpr h).ne'
    refine ⟨φ.symm u, φ.injective ?_⟩
    rw [map_pow,φ.apply_symm_apply]
    exact Units.ext ((Units.val_pow_eq_pow_val u 2).trans (Real.sq_sqrt h.le))
  · rintro ⟨b,rfl⟩
    rw [map_pow,Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero (φ b).ne_zero

include hv in
theorem real_pairing_radical (hζ : (primitiveRoots 2 K).Nonempty) (a : Fˣ) :
    (∀ b, WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b = 1) ↔ ∃ b : Fˣ, b ^ 2 = a := by
  rw [← real_pos_iff_square hv]
  have h (b : Fˣ) : WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b = 1 ↔
      ¬ (realPlaceRingEquiv hv (a : F) < 0 ∧ realPlaceRingEquiv hv (b : F) < 0) := by
    rw [← map_eq_one_iff (realPlaceRootsEquiv hζ hv) (realPlaceRootsEquiv hζ hv).injective,
      realPlaceRootsEquiv_kpNumberFieldPlacePairing, realQuadraticHilbertSymbol_eq_one_iff]
    rfl
  refine ⟨fun h' => lt_of_le_of_ne (le_of_not_gt ?_) ?_,
    fun h' b => (h b).mpr fun hb => h'.not_gt hb.1⟩
  · exact fun ha => (h a).mp (h' a) ⟨ha,ha⟩
  · exact ((map_ne_zero_iff _ (realPlaceRingEquiv hv).injective).mpr a.ne_zero).symm

private local instance : TopologicalSpace E := C.topology w

theorem real_positive_iff_det_square (x : E) :
    x ∈ (C.realPlaceSpinCover hv).positive ↔
      ∃ b : Fˣ, b ^ 2 = determinant (projection T x) := by
  rw [RealSpinCover.mem_positive, C.realPlaceSpinCover_proj hv, ← real_pos_iff_square hv]
  change _ ↔ 0 < realPlaceRingEquiv hv (projection T x).val.det
  rw [← RingEquiv.coe_toRingHom, RingHom.map_det]
  rfl

theorem archCentreProj_mem_iff (z : Z) :
    C.archCentreProj v z ∈ (archScalarSquare v r).range ↔
      z.val ∈ (C.realPlaceSpinCover hv).positive := by
  rw [C.real_positive_iff_det_square hv]
  constructor
  · rintro ⟨a,ha⟩
    change scalar (a ^ 2) = projection T z.val at ha
    rw [← ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    exact ⟨a ^ (r+1),pow_right_comm _ _ _⟩
  · intro hd
    have hz : e z.val ∈ Subgroup.center (Q).Extension := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨x,rfl⟩ := (e).surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property]
    have hright := kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs w z.val
    have hp : e z.val ∈ determinantPowerPreimage Q 2 := by
      change determinant (e z.val).right ∈ (powMonoidHom (α := Fˣ) 2).range
      rw [hright]
      exact hd
    have hn : ((2 : ℕ) : F) ≠ 0 := by
      simpa only [map_natCast] using
        (map_ne_zero (algebraMap K F)).mpr (Nat.cast_ne_zero.mpr (NeZero.ne 2))
    have hs (a b : Fˣ) : WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w b a =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹ :=
      congrArg Inv.inv (SteinbergSymbol.swap (placeSteinbergSymbol hζ w) a b)
    obtain ⟨a,b,ha,hb⟩ := exists_scalar_power_of_mem_center_of_det 2 Q
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w) c
      (kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w)
      (Nat.succ_pos r) hs hn (fun a => Subtype.ext a.property)
      (real_pairing_radical hv hζ) hz hp
    refine ⟨b,?_⟩
    change scalar (b ^ 2) = z.val.right
    rw [hb, ← ha, hright]

include hv in
theorem isOpen_archCentreProj_preimage :
    IsOpen (C.archCentreProj v ⁻¹' ((archScalarSquare v r).range : Set L)) := by
  have he : C.archCentreProj v ⁻¹' ((archScalarSquare v r).range : Set L) =
      Subtype.val ⁻¹' ((C.realPlaceSpinCover hv).positive : Set E) :=
    Set.ext fun z => C.archCentreProj_mem_iff hv z
  rw [he]
  exact (C.realPlaceSpinCover hv).isOpen_positive.preimage continuous_subtype_val

end Langlands.KazhdanPatterson.KPTraceCoverData

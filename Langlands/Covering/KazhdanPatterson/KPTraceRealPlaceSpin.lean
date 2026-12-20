import Langlands.Covering.KazhdanPatterson.KPTraceSpinInclusion
import Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPLeviContinuousBlock

/-! # Real spin coordinates on the arithmetic double cover -/

noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory NumberField WeilHilbertSymbol Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup

variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots 2 K).Nonempty}
  {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c) {w : InfinitePlace K} (hw : w.IsReal)
local notation "S" => (C.datum.localCocycle (.inr w))
local notation "T" => (realSpinKPCocycle r c)
local notation "B" => (NormalizedTwoCocycle.Extension (C.datum.localCocycle (.inr w)))
local notation "E" => (NormalizedTwoCocycle.Extension (realSpinKPCocycle r c))

/-- Linear coordinates at a real place, in any size. -/
def realLinearModel (r : ℕ) : GeneralLinear r (placeCompletion K (.inr w)) ≃ₜ* GeneralLinear r ℝ where
  toHomeomorph := realPlaceLinearHomeomorph hw r
  map_mul' := map_mul (Matrix.GeneralLinearGroup.map (realPlaceRingEquiv hw).toRingHom)

private theorem exists_spinEquiv :
    ∃ f : B ≃* E, (∀ x, projection T (f x) = realLinearModel hw r (projection S x)) ∧
      ∀ a, f (inl S a) = inl T (realPlaceRootsEquiv hζ hw a) := by
  let e := realPlaceRingEquiv hw
  let φ := realPlaceRootsEquiv hζ hw
  let H := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inr w)
  let hc := C.hc (.inr w)
  let ρ := C.ρ (.inr w)
  have hc' := typeASteinberg_ker_le_center_of_ringEquiv e.symm hc
  have hH : ∀ x y, realQuadraticHilbertSymbol (Units.map e.toMonoidHom x)
      (Units.map e.toMonoidHom y) = φ (H x y) := fun x y =>
    (realPlaceRootsEquiv_kpNumberFieldPlacePairing hζ hw x y).symm
  have h₂ : ((2 : ℕ) : placeCompletion K (.inr w)) ≠ 0 := by
    intro h
    have h' := congrArg e h
    rw [map_natCast, map_zero] at h'
    norm_num at h'
  let χ := φ.symm.toMonoidHom.comp ((realSpinSteinbergCoefficient r).comp
    (typeASteinbergKernelMap e.toRingHom)) / ρ
  have hdef : ∀ α a b, χ (typeASteinbergDefect α a b) = 1 := by
    intro α a b
    unfold χ
    rw [MonoidHom.div_apply, div_eq_one, MonoidHom.comp_apply, MonoidHom.comp_apply,
      typeASteinbergKernelMap_defect, realSpinSteinbergCoefficient_defect]
    rw [show realQuadraticHilbertSymbol (Units.map e.toRingHom.toMonoidHom a)
        (Units.map e.toRingHom.toMonoidHom b) = φ (H a b) from hH a b,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact (rootsOfUnity_two_inv (H a b)).symm.trans (C.hcoeff (.inr w) α a b).symm
  have hρ : ∀ k, realSpinSteinbergCoefficient r (typeASteinbergKernelMap e.toRingHom k) = φ (ρ k) := by
    intro k
    have hk := steinbergKernelCharacter_eq_one_of_defects hc χ 2 h₂ (fun a => Subtype.ext a.property) hdef k
    unfold χ at hk
    rw [MonoidHom.div_apply, div_eq_one, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq] at hk
    exact hk
  let M := kpLevelCoefficientMapData (steinbergPushoutCocycle hc ρ) (C.s (.inr w)) H c
    (steinbergPushoutCocycle hc ρ) H (MulEquiv.refl _).toMonoidHom (fun _ _ => rfl) (fun _ _ => rfl)
  let N := kpPullbackMapData e φ hc hc' ρ (realSpinSteinbergCoefficient r) hρ H
    realQuadraticHilbertSymbol c hH
  rw [realSpinKPCocycle_eq_pushout r hc' c]
  refine ⟨(M.toMulEquiv (MulEquiv.refl _).bijective Function.bijective_id).trans
    (N.toMulEquiv φ.bijective (generalLinearMap_bijective e)), fun _ => rfl, ?_⟩
  intro a
  change N.toMonoidHom (M.toMonoidHom (inl _ a)) = _
  rw [M.toMonoidHom_inl, N.toMonoidHom_inl]
  rfl

private def spinEquiv : B ≃* E := (C.exists_spinEquiv hw).choose

private theorem spinEquiv_proj (x : B) :
    projection T (C.spinEquiv hw x) = realLinearModel hw r (projection S x) :=
  (C.exists_spinEquiv hw).choose_spec.1 x

/-- Continuous coordinates respecting the arithmetic cover topology and real spin topology. -/
def realPlaceSpinIso : letI := C.topology (.inr w)
    B ≃ₜ* E := by
  letI := C.topology (.inr w)
  letI := C.group (.inr w)
  let f := C.spinEquiv hw
  let g := realLinearModel hw r
  have ht := (realSpinKP_isCoveringMap r c).isLocalHomeomorph
  have hpow := PowerMapOpenAtOne.of_localHomeomorph ht
    (powerMapOpenAtOne_generalLinear r 2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0))
  refine { toMulEquiv := f, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact continuous_lift_of_isLocalHomeomorph ht (C.powerMapOpenAtOne_place (.inr w))
      (T).ker_projection_le_center ((T).ker_projection_pow 2 fun a => Subtype.ext a.property)
      (g.toMonoidHom.comp (projection S)) (g.continuous.comp (C.proj (.inr w)).continuous)
      f.toMonoidHom (C.spinEquiv_proj hw)
  · apply continuous_lift_of_isLocalHomeomorph (C.proj (.inr w)) hpow
      (S).ker_projection_le_center ((S).ker_projection_pow 2 fun a => Subtype.ext a.property)
      (g.symm.toMonoidHom.comp (projection T)) (g.symm.continuous.comp ht.continuous) f.symm.toMonoidHom
    intro y
    change projection S (f.symm y) = g.symm (projection T y)
    apply g.injective
    rw [g.apply_symm_apply, ← C.spinEquiv_proj hw, show C.spinEquiv hw = f from rfl, f.apply_symm_apply]

theorem realPlaceSpinIso_proj (x : B) :
    projection T (C.realPlaceSpinIso hw x) = realLinearModel hw r (projection S x) :=
  C.spinEquiv_proj hw x

theorem realPlaceSpinIso_inl (a : rootsOfUnity 2 K) :
    C.realPlaceSpinIso hw (inl S a) = inl T (realPlaceRootsEquiv hζ hw a) :=
  (C.exists_spinEquiv hw).choose_spec.2 a

end Langlands.KazhdanPatterson.KPTraceCoverData

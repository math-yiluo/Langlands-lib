import Langlands.Covering.KazhdanPatterson.KPArchPolarSign
import Langlands.Covering.KazhdanPatterson.KPArchTraceSigns
import Langlands.Covering.KazhdanPatterson.KPArchDiagonalSquare
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison
import Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPTraceCompatibleCentre
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The real star coordinate in the principal polar section -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField WeilHilbertSymbol BaseChange
open NormalizedTwoCocycle.Extension (projection projection_surjective inl sectionMap
  range_inl_eq_ker_projection)
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) {v : InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w
local notation "φ" => realPlaceRingEquiv hv
local notation "Φ" => realPlaceRootsEquiv hζ hv
local notation "q" => Matrix.GeneralLinearGroup.map (φ).toRingHom

/-- The projection from the local quadratic cover to real matrices. -/
def realProjection : E →* G := (q).comp (projection S)

/-- Real image of the rational matrix. -/
def realImage : GeneralLinear 2 K →* G := (q).comp (baseChange K F 2)

local notation "p" => realProjection C hv
local notation "z₀" => C.diagonalSection w ![-1,-1]
local notation "d₀" => C.diagonalSection w ![-1,1]

theorem realProjection_neg : p z₀ = -1 := by
  change q (z₀).right = _
  rw [C.diagonalSection_right]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinear.Iwasawa.diagonalUnits_val]

theorem realProjection_flip : p d₀ = axisFlip := by
  change q (d₀).right = _
  rw [C.diagonalSection_right]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinear.Iwasawa.diagonalUnits_val, axisFlip_val]

theorem realProjection_surjective : Function.Surjective p :=
  (realPlaceLinearHomeomorph hv 2).surjective.comp (projection_surjective S)

theorem realProjection_ker : (p).ker = (projection S).ker := by
  ext e
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, realProjection, MonoidHom.comp_apply]
  exact map_eq_one_iff (q : GeneralLinear 2 F →* G) (realPlaceLinearHomeomorph hv 2).injective

theorem realProjection_covering :
    letI := C.topology w
    IsCoveringMap p := by
  let := C.topology w
  let := C.group w
  have hp := C.proj w
  have : T2Space (GeneralLinear 2 F) := (realPlaceLinearHomeomorph hv 2).symm.t2Space
  have := t2Space_of_group_local_homeomorph hp
  have h : IsProperMap (projection S) := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap (projection_surjective S)
    rw [← range_inl_eq_ker_projection]
    exact Set.finite_range _
  suffices IsCoveringMap (projection S) from this.homeomorph_comp (realPlaceLinearHomeomorph hv 2)
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply h.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ hp.isLocalHomeomorphOn
  intro g _
  apply Set.Finite.subset (Set.finite_range (fun a : rootsOfUnity 2 K => inl S a * sectionMap S g))
  intro e he
  change e.right = g at he
  exact ⟨e.left, he ▸ NormalizedTwoCocycle.Extension.inl_mul_sectionMap S e⟩

variable (x : GeneralLinear 2 K) (ht : x.val.trace ≠ 0)
local notation "g" => realImage hv x
local notation "a₂" => kpRankTwoTraceSigns (by decide : Even 2) x ht w

theorem realImage_trace : (g).val.trace = φ (algebraMap K F x.val.trace) := by
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  rfl

theorem realImage_det : (g).val.det = φ (algebraMap K F x.val.det) := by
  rw [RingHom.map_det, ← RingEquiv.coe_toRingHom, RingHom.map_det]
  rfl

include ht in
theorem realImage_trace_ne_zero : (g).val.trace ≠ 0 := by
  rw [realImage_trace]
  exact (map_ne_zero_iff _ (φ).injective).mpr ((map_ne_zero_iff _ (algebraMap K F).injective).mpr ht)

theorem real_sign :
    Φ a₂ = if 0 < (g).val.det ∧ (g).val.trace < 0 then realQuadraticNegOne else 1 := by
  rw [kpRankTwoTraceSigns_two x hζ ht w, realPlaceRootsEquiv_placeSteinbergSymbol,
    realQuadraticHilbertSymbol_apply, realImage_trace, realImage_det]
  change (if φ (algebraMap K F (-x.val.det)) < 0 ∧ φ (algebraMap K F x.val.trace) < 0
    then realQuadraticNegOne else 1) = _
  simp only [map_neg, neg_neg_iff_pos]

theorem real_correction :
    Φ (kpTraceDeterminantCorrection hζ c x w) =
      if (g).val.det < 0 then realQuadraticNegOne ^ c else 1 := by
  unfold kpTraceDeterminantCorrection
  dsimp only
  rw [map_zpow, realPlaceRootsEquiv_kpNumberFieldPlacePairing, realQuadraticHilbertSymbol_apply]
  have hd : ((Units.map (φ).toMonoidHom (GeneralLinear.determinant (baseChange K F 2 x))) : ℝ) =
      (g).val.det := by
    change φ (baseChange K F 2 x).val.det = _
    rw [← RingEquiv.coe_toRingHom, RingHom.map_det]
    rfl
  simp only [hd, and_self]
  split <;> norm_num [zpow_neg, rootsOfUnity_two_inv]

theorem real_sign_product :
    kpTraceDeterminantCorrection hζ c x w * a₂ =
      if (g).val.det < 0 then H (-1) (-1) ^ c else
        if (g).val.trace < 0 then H (-1) (-1) else 1 := by
  have h : Φ (H (-1) (-1)) = realQuadraticNegOne := by
    rw [realPlaceRootsEquiv_kpNumberFieldPlacePairing, realQuadraticHilbertSymbol_apply]
    simp
  apply (Φ).injective
  rw [map_mul, real_sign hv x ht, real_correction hv x]
  rcases (Matrix.GeneralLinearGroup.det_ne_zero (g)).lt_or_gt with hd | hd
  · simp [hd, not_lt.mpr hd.le, h]
  · by_cases t : (g).val.trace < 0 <;> simp [hd, not_lt.mpr hd.le, t, h]

theorem real_polarSign :
    polarSign z₀ d₀ (g) = inl S (kpTraceDeterminantCorrection hζ c x w * a₂) := by
  rw [real_sign_product hv x ht, polarSign, C.diagonalSection_neg_neg, C.diagonalSection_neg_one]
  split_ifs <;> simp

theorem real_star_lift :
    letI := C.topology w
    ∀ σ : PolarSection p, σ.lift ((g) ^ 2) = kpTraceStarCoordinate C x w a₂ := by
  let := C.topology w
  let := C.group w
  intro σ
  have hc : (p).ker ≤ Subgroup.center E := by
    rw [realProjection_ker]
    exact (S).ker_projection_le_center
  have h₂ : ∀ k : (p).ker, k.val ^ 2 = 1 := by
    rw [realProjection_ker]
    exact fun k => (S).ker_projection_pow 2 (fun a => Subtype.ext a.property) k.val k.property
  let e := sectionMap S (baseChange K F 2 x)
  have he : p e = g := rfl
  have ht' : (p e).val.trace ≠ 0 := he.symm ▸ realImage_trace_ne_zero hv x ht
  have hh := σ.lift_square_sign (realProjection_covering C hv) (realProjection_surjective C hv)
    hc h₂ z₀ d₀ (realProjection_neg C hv) (realProjection_flip C hv) e ht'
  rw [he, real_polarSign C hv x ht, map_mul, mul_assoc] at hh
  exact hh

/-- On the entire conjugacy orbit of the real star coordinate the transferred function
is given by the unsigned half-angle formula on the projected orbit. -/
theorem real_star_transfer (χ : (p).ker →* ℂ) (f : G → ℂ) (u : E) :
    letI := C.topology w
    ∀ σ : PolarSection p,
      σ.transfer χ f (u * kpTraceStarCoordinate C x w a₂ * u⁻¹) =
        halfTransfer f (p u * (g) ^ 2 * (p u)⁻¹) := by
  let := C.topology w
  let := C.group w
  intro σ
  obtain ⟨r, hr⟩ := exists_correctsTrace («g» := g) (by
    rw [realTrace_eq]
    exact mul_ne_zero (inv_ne_zero (radius_pos _).ne') (realImage_trace_ne_zero hv x ht))
  have hd : 0 < ((g) ^ 2).val.det := by
    rw [sq, Units.val_mul, Matrix.det_mul, ← sq]
    exact sq_pos_of_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _)
  have ht' : -2 < realTrace ((g) ^ 2) := by
    have hb : -2 < realTrace ((r * (g)) ^ 2) := by
      rw [realTrace_sq hr.2.2.1]
      linarith [sq_pos_of_ne_zero hr.2.2.2.ne']
    rwa [hr.2.1.mul_pow, hr.1, one_mul] at hb
  rw [← real_star_lift C hv x ht σ, ← σ.lift_conj hd ht' (realProjection_covering C hv)]
  apply σ.transfer_lift
  exact mem_polarDomain_of_trace (by rw [det_conj]; exact hd) (by rw [realTrace_conj]; exact ht')

end Langlands.KazhdanPatterson.KPArchRadial

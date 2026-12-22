import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelTransfer

/-! # The signed square in real spin coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap projection_sectionMap)
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {m : ℕ} (c : ℤ)
local notation "G" => (Langlands.GeneralLinear m ℝ)
local notation "τ" => (realSpinKPCocycle m c)
local notation "E" => (NormalizedTwoCocycle.Extension τ)

/-- The square of a lift in the real spin model, corrected by the determinant
self-pairing and the prescribed sign. -/
def realSignedSquare (b : ℤˣ) (x : G) : E :=
  inl τ (realQuadraticHilbertSymbol (determinant x) (determinant x) ^ (-c)) *
    (inl τ (kpSignRootOfUnity (by decide) b) * kpNthPowerLift τ 2 x)

theorem projection_realSignedSquare (b : ℤˣ) (x : G) :
    projection τ (realSignedSquare c b x) = x ^ 2 := by
  rw [realSignedSquare, map_mul, map_mul, projection_kpNthPowerLift]
  change 1 * (1 * _) = _
  rw [one_mul, one_mul]

theorem realSignedSquare_conj (b : ℤˣ) (y : E) (x : G) :
    realSignedSquare c b (projection τ y * x * (projection τ y)⁻¹) =
    y * realSignedSquare c b x * y⁻¹ := by
  have hd : determinant (projection τ y * x * (projection τ y)⁻¹) = determinant x := by
    rw [map_mul,map_mul,map_inv,mul_comm _ (determinant x),mul_inv_cancel_right]
  have he (z : rootsOfUnity 2 ℝ) (u : E) : y * (inl τ z * u) = inl τ z * (y*u) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center τ z), mul_assoc]
  rw [realSignedSquare, realSignedSquare, hd,
    kpNthPowerLift_conj τ (n := 2) (fun a => Subtype.ext a.property),he,he]
  simp only [mul_assoc]

theorem continuous_realSignedSquare (b : ℤˣ) : Continuous (realSignedSquare (m := m) c b) := by
  have hp := realSpinKP_isCoveringMap m c
  have hq := hp.isOpenMap.isQuotientMap hp.continuous
    (NormalizedTwoCocycle.Extension.projection_surjective τ)
  have hs : Continuous (kpNthPowerLift τ 2) := by
    apply hq.continuous_iff.mpr
    rw [show kpNthPowerLift τ 2 ∘ projection τ = fun y : E => y ^ 2 from
      funext fun y => (pow_eq_kpNthPowerLift τ (n := 2) (fun z => Subtype.ext z.property) y).symm]
    exact continuous_id.pow 2
  have hd : Continuous (fun x : G => ((determinant x : ℝˣ) : ℝ)) :=
    (Units.continuous_val (M := Matrix (Fin m) (Fin m) ℝ)).matrix_det
  have hc : IsClopen {x : G | (determinant x : ℝ) < 0} := by
    refine ⟨?_,isOpen_lt hd continuous_const⟩
    convert isClosed_le hd (continuous_const (y := (0 : ℝ))) using 1
    ext x
    change (determinant x : ℝ) < 0 ↔ (determinant x : ℝ) ≤ 0
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (determinant x).ne_zero⟩
  refine Continuous.mul ?_ (continuous_const.mul hs)
  change Continuous (fun x : G => inl τ (realQuadraticHilbertSymbol
    (determinant x) (determinant x) ^ (-c)))
  simp only [realQuadraticHilbertSymbol_apply, and_self, apply_ite (fun z => z ^ (-c)),
    apply_ite (inl τ)]
  refine Continuous.if (p := fun x : G => (determinant x : ℝ) < 0) ?_ continuous_const continuous_const
  intro x hx
  rw [hc.frontier_eq] at hx
  exact hx.elim

namespace KPTraceCoverData
variable {c} {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots 2 K).Nonempty}
  (C : KPTraceCoverData hζ m c) {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear m F)
local notation "B" => (baseChange K F m)
local notation "S" => (C.datum.localCocycle w)
local notation "A" => (NormalizedTwoCocycle.Extension S)
local notation "e" => (C.realPlaceSpinIso hv)
local notation "p" => (realLinearModel hv m)
local notation "φ" => (realPlaceRootsEquiv hζ hv)
private local instance : TopologicalSpace A := C.topology w

theorem realLinearModel_determinant (x : L) :
    Units.map (realPlaceRingEquiv hv).toMonoidHom (determinant x) = determinant (p x) := by
  apply Units.ext
  change realPlaceRingEquiv hv x.val.det = _
  rw [← RingEquiv.coe_toRingHom, RingHom.map_det]
  rfl

omit [NumberField K] in
theorem realPlaceRootsEquiv_sign (b : ℤˣ) :
    φ (kpSignRootOfUnity (by decide) b) = kpSignRootOfUnity (by decide) b := by
  apply Subtype.ext
  apply Units.ext
  change InfinitePlace.embedding_of_isReal hv ((b : ℤ) : K) = ((b : ℤ) : ℝ)
  rw [map_intCast]

theorem realPlaceSpinIso_star (b : ℤˣ) (x : GeneralLinear m K) :
    e (kpTraceStarCoordinate C x w (kpSignRootOfUnity (by decide) b)) =
      realSignedSquare c b (p (B x)) := by
  have hc : φ (kpTraceDeterminantCorrection hζ c x w) =
      realQuadraticHilbertSymbol (determinant (p (B x))) (determinant (p (B x))) ^ (-c) := by
    unfold kpTraceDeterminantCorrection
    dsimp only
    rw [map_zpow, realPlaceRootsEquiv_kpNumberFieldPlacePairing, realLinearModel_determinant]
    norm_num
  unfold kpTraceStarCoordinate kpTraceLocalPower kpNthPowerLift
  rw [map_mul,map_mul,C.realPlaceSpinIso_inl hv,C.realPlaceSpinIso_inl hv,hc,
    realPlaceRootsEquiv_sign, map_pow, pow_eq_kpNthPowerLift τ (n := 2)
      (fun z => Subtype.ext z.property), C.realPlaceSpinIso_proj hv, projection_sectionMap]
  rfl

theorem coverOrbitalIntegral_realSignedSquare (b : ℤˣ) (x : GeneralLinear m K) (u : A → ℂ)
    (ν : Measure (LeftQuotient (glCentralizer (B x)))) :
    coverOrbitalIntegral S (B x) (kpTraceStarCoordinate C x w (kpSignRootOfUnity (by decide) b)) ν u =
      orbitalIntegral (B x) ν (((u ∘ (e).symm) ∘ realSignedSquare c b) ∘ p) := by
  apply integral_congr_ae
  filter_upwards with q
  let y := Quotient.out q
  let δ := kpTraceStarCoordinate C x w (kpSignRootOfUnity (by decide) b)
  have he : e ((sectionMap S y)⁻¹ * δ * sectionMap S y) =
      realSignedSquare c b (p (y⁻¹ * B x * y)) := by
    have h := realSignedSquare_conj c b (e (sectionMap S y)⁻¹) (p (B x))
    rw [C.realPlaceSpinIso_proj hv, map_inv, projection_sectionMap, map_inv, inv_inv,
      map_inv, inv_inv] at h
    rw [map_mul,map_mul,map_inv,show e δ = _ from C.realPlaceSpinIso_star hv b x,
      map_mul,map_mul,map_inv,h]
  conv => rhs; rw [← Quotient.out_eq q]
  change u ((sectionMap S y)⁻¹ * δ * sectionMap S y) =
    u ((e).symm (realSignedSquare c b (p (y⁻¹ * B x * y))))
  rw [← he, ContinuousMulEquiv.symm_apply_apply]

end KPTraceCoverData
end Langlands.KazhdanPatterson

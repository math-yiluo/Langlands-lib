import Langlands.Covering.KazhdanPatterson.KPLeviDeterminantSupport
import Langlands.Covering.KazhdanPatterson.KPLeviPlaceHecke

/-! # Scalar tests on genuine spherical coefficients of a local Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel Langlands.UnitaryOccurrence
open NormalizedTwoCocycle.Extension (projection inl)
open scoped commutatorElement _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Group G]

/-- On pairs of fixed vectors the matrix coefficient at `g` is a common
multiple of the inner product. -/
def ScalarOnFixedPairs (π : G →* (E →L[ℂ] E)) (L : Subgroup G) (g : G) : Prop :=
  ∃ b : ℂ, ∀ x ∈ fixedSpace π L, ∀ y ∈ fixedSpace π L, ⟪y,π g x⟫_ℂ = b * ⟪y,x⟫_ℂ

private theorem trivial_commutator_scalar {π : G →* (E →L[ℂ] E)}
    (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ) {g z : G} {b : ℂ}
    (hb : ∀ v, π ⁅z,g⁆ v = b • v) {x y : E} (hx : π z x = x) (hy : π z y = y)
    (hne : ⟪y,π g x⟫_ℂ ≠ 0) : b = 1 := by
  have ht : π z (π g x) = b • π g x := by
    have hz : π z⁻¹ x = x := by
      calc
        _ = π z⁻¹ (π z x) := congrArg (π z⁻¹) hx.symm
        _ = x := by rw [← mul_apply_eq_comp, ← map_mul,inv_mul_cancel,map_one]; rfl
    have hc : ⁅z,g⁆ * g = z * g * z⁻¹ := by
      rw [commutatorElement_def,mul_assoc,inv_mul_cancel,mul_one]
    rw [← hb]
    change _ = (π ⁅z,g⁆ * π g) x
    rw [← map_mul,hc,map_mul,mul_apply_eq_comp,hz,map_mul]
    rfl
  have h := hu z y (π g x)
  rw [hy,ht,inner_smul_right] at h
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {B : BlockShape r}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
local notation "M" => leviPreimage B σ
local notation "P" => coveredLeviBlockProjection B σ
local notation "K" => D.lift.range.comap (leviPreimage B σ).subtype
local notation "ι" => leviPreimageCoefficientInclusion B σ

include m hA hκ hskew in
/-- A compact lift can be used in the block commutator formula, since the
commutator depends only on the two commuting projections. -/
theorem exists_level_commutator (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (g : M) (i : Fin B.length) (a : Fˣ) (ha : a ∈ FML.unitGroup F) :
    ∃ z ∈ K, ⁅z,g⁆ = ι (H a (blockScalarCommutatorUnit B c i (P g))) := by
  let t : Fin B.length → Fˣ := Pi.mulSingle i a
  have ht (j) : t j ∈ FML.unitGroup F := by
    by_cases h : j = i
    · simpa only [t,h,Pi.mulSingle_eq_same] using ha
    · rw [show t j = 1 from Pi.mulSingle_eq_of_ne h _]
      exact one_mem _
  obtain ⟨z,hz⟩ := exists_kpLevelScalar B hD t ht
  let w := B.blockScalarToCenter F t
  let l := coveredLeviCentralLift B c κ H σ m w
  have hl : l.val.right = B.leviEmbedding F w.val := rfl
  have he : z.val.val.right = l.val.right := by
    rw [hl]
    exact hz.trans (leviEmbedding_scalar_diagonal B t).symm
  have hc : Commute l.val.right g.val.right := by
    rw [hl]
    have h := (show Commute w.val (P g) from (Subgroup.mem_center_iff.mp w.property _).symm).map
      (B.leviEmbedding F)
    rw [leviEmbedding_coveredLeviBlockProjection] at h
    exact h
  have hcomm : ⁅z.val,g⁆ = ⁅l,g⁆ := by
    apply Subtype.ext
    change (M).subtype ⁅z.val,g⁆ = (M).subtype ⁅l,g⁆
    rw [map_commutatorElement,map_commutatorElement]
    change ⁅z.val.val,g.val⁆ = ⁅l.val,g.val⁆
    rw [CentralTwoCocycle.commutator_of_commute _ _ _ (by rwa [he]),
      CentralTwoCocycle.commutator_of_commute _ _ _ hc,he]
  refine ⟨z.val,z.property.1,hcomm.trans ?_⟩
  rw [show l = coveredLeviCentralLift B c κ H σ m w from rfl,
    commutatorElement_coveredLeviCentralLift,show w = B.blockScalarToCenter F (Pi.mulSingle i a) from rfl,
    blockScalarToCenter_mulSingle,blockLeviCocycle_centralCommutatorCharacter B c κ H hκ hskew n hn hA]
  rfl

variable {π : leviPreimage B σ →* (E →L[ℂ] E)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ)
  (hg : ∀ a x, π (leviPreimageCoefficientInclusion B σ a) x = (ε.val a : ℂ) • x)

include m hA hκ hskew hu hg in
theorem KPBlockUnitSupport.of_fixed_pair (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (g : M) {x y : E} (hx : x ∈ fixedSpace π K) (hy : y ∈ fixedSpace π K)
    (hne : ⟪y,π g x⟫_ℂ ≠ 0) : KPBlockUnitSupport B H c (P g) := by
  intro i a ha
  obtain ⟨z,hz,he⟩ := exists_level_commutator m hA hκ hskew hD g i a ha
  apply ε.property
  rw [map_one]
  apply Units.ext
  exact trivial_commutator_scalar hu (z := z) (g := g) (fun v => by rw [he,hg])
    (mem_fixedSpace.mp hx z hz) (mem_fixedSpace.mp hy z hz) hne

include m hA hκ hu hg in
/-- To prove scalarity for the whole Levi it suffices to test the blockwise
power subgroup with the original fixed vectors. -/
theorem ScalarOnFixedPairs.of_levi_power [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (h1 : KPMezoAssumptionOne n r c) (hr : 1 < r) (hres : (n : 𝓀[F]) ≠ 0)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hp : ∀ g ∈ coveredLeviPowerSubgroup B n σ, ScalarOnFixedPairs π K g) (g : M) :
    ScalarOnFixedPairs π K g := by
  by_cases h : KPBlockUnitSupport B H c (P g)
  · obtain ⟨z,hz,hgz⟩ := h.correct hζ hH h1 hr hA hres hD g
    obtain ⟨b,hb⟩ := hp _ hgz
    refine ⟨b,fun x hx y hy => ?_⟩
    have he := hb x hx y hy
    rw [map_mul,mul_apply_eq_comp,mem_fixedSpace.mp hx _ ((K).inv_mem hz)] at he
    exact he
  · refine ⟨0,fun x hx y hy => ?_⟩
    rw [zero_mul]
    exact Classical.byContradiction fun hne => h (KPBlockUnitSupport.of_fixed_pair m hA hκ
      (hilbert_swap hζ hH) hu hg hD g hx hy hne)

end Langlands.KazhdanPatterson

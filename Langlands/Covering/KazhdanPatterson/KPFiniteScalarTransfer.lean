import Langlands.Covering.KazhdanPatterson.KPFiniteScalarDensity
import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransferProof
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-! # The scalar normalization of finite rank-two transfer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis Filter GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}
local notation "G" => GeneralLinear 2 F
local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

namespace RankTwoAffine
open private continuous_entry abs_local slope_ne from
  Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransferProof

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
open _root_.Polynomial in
private theorem regular_pow (x : G) (hx : IsRegularSemisimple x)
    (hs : kpRankTwoSlope n (kpRankTwoParameters x) ≠ 0) : IsRegularSemisimple (x ^ n) := by
  have hw : BaseChange.weylDiscriminant x ≠ 0 := by
    obtain ⟨h, e⟩ := BaseChange.det_ordinaryWeylDifferential x hx
    exact e ▸ h.ne_zero
  have hn : BaseChange.weylDiscriminant (x ^ n) ≠ 0 := by
    rw [RankTwoPower.weyl_eq x n rfl]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) x.det_ne_zero)
      (pow_ne_zero _ x.det_ne_zero)) hw
  let y := x ^ n
  let d := 4 * y.val.det - y.val.trace ^ 2
  have hd : d ≠ 0 := by
    rw [BaseChange.weylDiscriminant_fin_two] at hn
    intro h
    exact hn (sub_eq_zero.mpr ((eq_div_iff y.det_ne_zero).mpr (sub_eq_zero.mp h)))
  change y.val.charpoly.Separable
  rw [Matrix.charpoly_fin_two]
  refine ⟨C d⁻¹ * 4, -C d⁻¹ * (2 * X - C y.val.trace), ?_⟩
  have he : C d⁻¹ * C d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  rw [show C d = 4 * C y.val.det - C y.val.trace ^ 2 by simp [d, C_ofNat]] at he
  simp [derivative_pow, C_ofNat]
  linear_combination he

private theorem scalar_data [NeZero n] (he : Even n) (a : Fˣ) :
    ∀ᶠ q in 𝓝 (a.val, (0 : F)), kpRankTwoSlope n q ≠ 0 ∧
      ∀ x : G, kpRankTwoParameters x = q → IsRegularSemisimple (x ^ n) →
        kpWeylDiscriminantFactor (x ^ n) = abv (n : F) * kpWeylDiscriminantFactor x ∧
          kpStarSign x = kpQuadraticEntrySign (-(a.val ^ 2)) (2 * a.val) := by
  have := LocalFieldTopology.t2Space F
  let p : F × F := (a.val, 0)
  let d : F × F → F := fun q => q.1 ^ 2 - q.2
  let r : F × F → F := fun q => kpRankTwoSlope n q ^ 2 * d q / d q ^ n
  have hd : d p ≠ 0 := by simp [d, p]
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs : kpRankTwoSlope n p ≠ 0 := slope_ne hn hd (.inl rfl)
  have hv : r p = (n : F) ^ 2 := by
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [r, kpRankTwoSlope, p, RankTwoPower.slope_zero_disc, Nat.cast_succ,
        d, sub_zero, mul_pow, pow_succ (a.val ^ 2), ← pow_mul, mul_comm k 2]
      field_simp
  have hc : Continuous d := (continuous_fst.pow 2).sub continuous_snd
  have hb : Continuous (kpRankTwoSlope (F := F) n) := continuous_entry n 0 1
  have hr : ContinuousAt r p := ((hb.pow 2).mul hc).continuousAt.div
    (hc.pow n).continuousAt (pow_ne_zero n hd)
  have h0 : r p ≠ 0 := hv.symm ▸ pow_ne_zero 2 hn
  have ht : Continuous (fun q : F × F => 2 * q.1) := continuous_const.mul continuous_fst
  have ht0 : 2 * p.1 ≠ 0 := mul_ne_zero two_ne_zero a.ne_zero
  filter_upwards [hb.continuousAt.eventually_ne hs, hr.eventually (abs_local h0),
    kpQuadraticEntrySign_eventually (neg_ne_zero.mpr hd) ht0 (hc.neg.tendsto p) (ht.tendsto p)]
    with q hq h1 h2
  refine ⟨hq, fun x hx hxreg => ⟨?_, ?_⟩⟩
  · rw [kpRankTwoSlopeWeyl x n hx]
    change Real.sqrt (abv (r q)) * _ = _
    rw [h1, hv, map_pow, Real.sqrt_sq (AbsoluteValue.nonneg _ _)]
  · rw [kpRankTwoTraceSign (NeZero.ne n) he x hxreg]
    simp only [p, d, sub_zero] at h2
    rw [← h2, ← hx]
    simp [kpRankTwoParameters]
    congr 1
    ring

end RankTwoAffine

/-- The lift at a scalar obtained by continuing the regular star sign in trace and determinant. -/
def kpFiniteScalarLift (τ : CentralTwoCocycle G (rootsOfUnity n F)) (he : Even n) (a : Fˣ) :
    τ.Extension :=
  inl τ (kpSignRootOfUnity he (kpQuadraticEntrySign (-(a.val ^ 2)) (2 * a.val))) *
    kpNthPowerLift τ n (scalar a)

open RankTwoAffine
open private RankTwoAffine.compact_bound RankTwoAffine.orbital from
  Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransferProof
variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
local notation "σ" => κ.pointwiseMul (determinantTwist H 0)

private theorem scalar_local (a : Fˣ) {V : Set (F × F)} (hV : IsClopen V)
    (hp : (a.val, (0 : F)) ∈ V) (f : SchwartzBruhat G) (g₀ : G → ℂ)
    (hg : IsLocallyConstant g₀) (hk : HasCompactSupport ((kpRankTwoParameters ⁻¹' V).indicator g₀))
    (horb : ∀ x : G, IsRegularSemisimple x → kpRankTwoParameters x ∈ V →
      ∀ ν : Measure (QuotientIntegration.LeftQuotient (BaseChange.glCentralizer x)), ν.Regular →
        (∀ u, MeasurePreserving (QuotientIntegration.rightTranslate _ u) ν ν) →
          orbitalIntegral x ν f = orbitalIntegral x ν g₀) : f (scalar a) = g₀ (scalar a) := by
  classical
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have hπ : Continuous (kpRankTwoParameters (F := F)) := by
    have hv : Continuous (fun x : G => x.val) := Units.continuous_val
    exact (hv.matrix_trace.div_const _).prodMk
      (((hv.matrix_trace.div_const _).pow 2).sub hv.matrix_det)
  let U := kpRankTwoParameters ⁻¹' V
  let g : SchwartzBruhat G := ⟨U.indicator g₀,
    ((⟨g₀,hg⟩ : LocallyConstant G ℂ).indicator (hV.preimage hπ)).isLocallyConstant, hk⟩
  let l : SchwartzBruhat G := ⟨U.indicator f,
    ((⟨f,f.locallyConstant⟩ : LocallyConstant G ℂ).indicator (hV.preimage hπ)).isLocallyConstant,
    f.hasCompactSupport.mono (by
      intro x hx
      by_cases h : x ∈ U
      · simpa only [Function.mem_support, Set.indicator_of_mem h] using hx
      · exact False.elim (hx (Set.indicator_of_notMem h _)))⟩
  have ha : (scalar a : G) ∈ U := by
    have hv : kpRankTwoParameters (scalar a : G) = (a.val, 0) := by
      simp [kpRankTwoParameters, scalar, Matrix.GeneralLinearGroup.coe_scalar]
    simpa only [U, Set.mem_preimage, hv] using hp
  suffices hh : l (scalar a) = g (scalar a) by
    change U.indicator f (scalar a) = U.indicator g₀ (scalar a) at hh
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha] at hh
    exact hh
  apply kpScalar_eq_of_orbitalEq
  intro x hx ν hr hi
  have hcut (b : G → ℂ) : orbitalIntegral x ν (U.indicator b) =
      if x ∈ U then orbitalIntegral x ν b else 0 := by
    classical
    unfold orbitalIntegral twistedOrbitalIntegral
    have heq (q : _) : twistedOrbitFunction (MonoidHom.id G) x (U.indicator b) q =
        if x ∈ U then twistedOrbitFunction (MonoidHom.id G) x b q else 0 := by
      rw [← Quotient.out_eq q]
      let u := Quotient.out q
      change U.indicator b (u⁻¹ * x * u) = if x ∈ U then b (u⁻¹ * x * u) else 0
      have hv : kpRankTwoParameters (u⁻¹ * x * u) = kpRankTwoParameters x := by
        unfold kpRankTwoParameters
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.mul_inv, one_mul,
          Matrix.det_mul, Matrix.det_mul, mul_comm _ (u.val.det), ← mul_assoc u.val.det,
          ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
      simp [Set.indicator, U, hv]
    split <;> rename_i h <;> simp [funext heq, h]
  change orbitalIntegral x ν (U.indicator f) = orbitalIntegral x ν (U.indicator g₀)
  rw [hcut, hcut]
  split
  · rename_i hu
    exact horb x hx hu ν hr hi
  · rfl

/-- At every scalar the finite matching identity forces the factor `|n|`. -/
theorem kpFiniteScalarTransfer [NeZero n] (he : Even n) (D : LocalSplitData (projection σ))
    (f : SchwartzBruhat G) :
    letI := D.topology
    ∀ φ : SchwartzBruhat (σ).Extension,
      (∀ x : G, IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity σ f φ x (kpTwistedStarMap hn κ H 0 x)) →
      ∀ a : Fˣ, f (scalar a) = (abv (n : F) : ℂ) * φ (kpFiniteScalarLift σ he a) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  have := LocalFieldTopology.generalLinear_t2Space F 2
  intro φ hmatch a
  classical
  have hA (z : rootsOfUnity n F) : z ^ n = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]; exact z.property)
  obtain ⟨V,hVc,hV,hp,hsub⟩ := exists_compact_clopen (scalar_data he a)
  have hC := φ.hasCompactSupport.image D.continuous_projection
  obtain ⟨K,hK,hmem⟩ := RankTwoAffine.compact_bound (NeZero.ne n) hVc (fun q hq => (hsub hq).1) hC
  let s := kpQuadraticEntrySign (-(a.val ^ 2)) (2 * a.val)
  let S : G → (σ).Extension := fun x => inl σ (kpSignRootOfUnity he s) * kpNthPowerLift σ n x
  have hS : Continuous S := continuous_const.mul (continuous_kpNthPowerLift σ D hA)
  have hproj (x : G) : projection σ (S x) = x ^ n := by
    unfold S
    rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl,
      one_mul, kpNthPowerLift, map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap]
  let U := kpRankTwoParameters ⁻¹' V
  let g₀ : G → ℂ := fun x => (abv (n : F) : ℂ) * φ (S x)
  have hg : IsLocallyConstant g₀ := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [(hS.tendsto x).eventually (φ.locallyConstant.eventually_eq _)] with y hy
    exact congrArg ((abv (n : F) : ℂ) * ·) hy
  have hk : HasCompactSupport (U.indicator g₀) := by
    refine HasCompactSupport.intro hK (fun x hx => ?_)
    by_cases h : x ∈ U
    · have hh : φ (S x) = 0 := by
        by_contra hv
        exact hx (hmem x h ⟨S x, subset_tsupport φ hv, hproj x⟩)
      rw [Set.indicator_of_mem h]
      simp [g₀, hh]
    · exact Set.indicator_of_notMem h _
  refine scalar_local a hV hp f g₀ hg hk ?_
  intro x hx hu ν hr hi
  have hxreg := regular_pow x hx (hsub hu).1
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx).ne')
  rw [← hmatch x hxreg ν hr hi]
  refine RankTwoAffine.orbital hn κ H g₀ φ x hxreg ?_ ν hr hi
  intro y hy hyreg
  obtain ⟨hweyl,hsign⟩ := (hsub hu).2 y hy hyreg
  have hstar : kpTwistedStarMap hn κ H 0 y = S y := by
    simp [kpTwistedStarMap, kpDeterminantStarCorrection, kpStarMap, he, hsign, S, s]
  rw [hweyl, hstar, Complex.ofReal_mul]
  unfold g₀
  ring

end Langlands.KazhdanPatterson

import Langlands.Analysis.SplitCompactFactorization
import Langlands.Covering.KazhdanPatterson.KPSplitPowerIntegral
import Langlands.Global.AdelicBlockDeterminantCharacter
import Langlands.Global.AdelicGLIwasawa
import Langlands.Global.ArchimedeanGL

/-! # A smooth splitting of logarithmic block heights at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Matrix.Norms.Operator NNReal
open NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open AdelicBlockDeterminantCharacter PositiveRealTorus

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "V" => EuclideanSpace ℝ (Fin B.length)
local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "A" => ArchimedeanMatrix K n

/-- The logarithms of the normalized archimedean determinants of the
actual diagonal blocks, with all real and complex place multiplicities. -/
def kpInfiniteBlockHeight : Q →* Multiplicative V where
  toFun q := Multiplicative.ofAdd (WithLp.toLp 2 fun i => kpSplitLog
    (infiniteBlockDeterminantNorm K B i (B.leviProjection (InfiniteAdeles K) q)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [kpSplitLog]
  map_mul' q q' := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [kpSplitLog_mul]

theorem continuous_kpInfiniteBlockHeight : Continuous (kpInfiniteBlockHeight K B) := by
  change Continuous (fun q : Q => WithLp.toLp 2 fun i => kpSplitLog
    (infiniteBlockDeterminantNorm K B i (B.leviProjection (InfiniteAdeles K) q)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => kpSplitLog.continuous.comp
    ((infiniteBlockDeterminantNorm K B i).continuous.comp (B.leviProjectionContinuous (InfiniteAdeles K)).continuous))

/-- A scalar on a block of size `d` whose log determinant norm is `t`
when the size is positive. -/
def kpInfiniteBlockScalar (d : ℕ) : Multiplicative ℝ →* InfiniteAdelicGL K d where
  toFun t := Matrix.GeneralLinearGroup.scalar (Fin d) (PositiveRealIdeles.infinite K
    (expUnit (t.toAdd / (d * (Module.finrank ℚ K : ℝ)))))
  map_one' := by
    have he : expUnit 0 = 1 := by
      apply Units.ext
      apply NNReal.eq
      simp
    rw [show (1 : Multiplicative ℝ).toAdd = 0 from rfl, zero_div, he, map_one, map_one]
  map_mul' x y := by
    have he (r s : ℝ) : expUnit (r+s) = expUnit r * expUnit s := by
      apply Units.ext
      apply NNReal.eq
      simp [Real.exp_add]
    rw [show (x*y).toAdd = x.toAdd + y.toAdd from rfl, add_div, he, map_mul, map_mul]

private theorem norm_infinite_scalar (x : ℝ≥0ˣ) :
    IdeleAbsoluteValue.infinite K (PositiveRealIdeles.infinite K x) = x ^ Module.finrank ℚ K := by
  apply Units.ext
  apply NNReal.eq
  change (∏ v : NumberField.InfinitePlace K, ‖PositiveRealIdeles.realEmbedding K v ((x : ℝ≥0) : ℝ)‖ ^ v.mult) = _
  simp only [PositiveRealIdeles.norm_realEmbedding,abs_of_nonneg (NNReal.coe_nonneg _)]
  rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  rfl

theorem kpInfiniteBlockScalar_log (d : ℕ) (hd : 0 < d) (t : ℝ) :
    kpSplitLog (infiniteDeterminantNorm K d (kpInfiniteBlockScalar K d (Multiplicative.ofAdd t))) = t := by
  change kpSplitLog (IdeleAbsoluteValue.infinite K (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.scalar (Fin d) (PositiveRealIdeles.infinite K
      (expUnit (t / (d * (Module.finrank ℚ K : ℝ)))))))) = _
  rw [Matrix.GeneralLinearGroup.det_scalar,Fintype.card_fin,map_pow,norm_infinite_scalar,
    kpSplitLog_pow,kpSplitLog_pow,smul_eq_mul,smul_eq_mul]
  have he (u : ℝ) : kpSplitLog (expUnit u) = u := log_expUnit _
  rw [he,← mul_assoc, mul_div_cancel₀ _ (mul_pos (by exact_mod_cast hd) (degree_pos K)).ne']

/-- Positive block scalars give a group section of the full block height. -/
def kpInfiniteBlockSection : Multiplicative V →* Q :=
  (B.leviInParabolic (InfiniteAdeles K)).comp {
    toFun := fun t i => kpInfiniteBlockScalar K (B.size i) (Multiplicative.ofAdd (t.toAdd i))
    map_one' := funext fun i => map_one (kpInfiniteBlockScalar K (B.size i))
    map_mul' := fun t u => funext fun i => map_mul (kpInfiniteBlockScalar K (B.size i))
      (Multiplicative.ofAdd (t.toAdd i)) (Multiplicative.ofAdd (u.toAdd i)) }

theorem kpInfiniteBlockHeight_section (t : Multiplicative V) :
    kpInfiniteBlockHeight K B (kpInfiniteBlockSection K B t) = t := by
  apply Multiplicative.toAdd.injective
  ext i
  change kpSplitLog (infiniteBlockDeterminantNorm K B i (B.leviProjection (InfiniteAdeles K)
    (B.leviInParabolic (InfiniteAdeles K) (fun j => kpInfiniteBlockScalar K (B.size j)
      (Multiplicative.ofAdd (t.toAdd j)))))) = t.toAdd i
  rw [B.leviProjection_section]
  exact kpInfiniteBlockScalar_log K _ (B.positive i) (t.toAdd i)

private theorem smooth_real_embedding : ContDiff ℝ ∞ (fun x =>
    InfiniteAdeleRing.ringEquiv_mixedSpace K (PositiveRealIdeles.infiniteRealEmbedding K x)) := by
  let f := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
    (PositiveRealIdeles.infiniteRealEmbedding K)
  have hf : Continuous f := (continuous_infiniteAdeleCoordinates K).comp
    (PositiveRealIdeles.continuous_infiniteRealEmbedding K)
  exact (f.toAddMonoidHom.toRealLinearMap hf).contDiff

/-- The section is smooth in the ambient real matrix coordinates. -/
theorem smooth_kpInfiniteBlockSection : ContDiff ℝ ∞ (fun t : V =>
    (archimedeanGLCoordinates K n (kpInfiniteBlockSection K B (Multiplicative.ofAdd t)).val).val) := by
  let M : V → A := fun t =>
    (archimedeanGLCoordinates K n (kpInfiniteBlockSection K B (Multiplicative.ofAdd t)).val).val
  let L : (Fin n → Fin n → mixedEmbedding.mixedSpace K) →L[ℝ] A :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  suffices h : ContDiff ℝ ∞ (fun t : V => fun a b => M t a b) from L.contDiff.comp h
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  obtain ⟨⟨i,u⟩,rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := B.indexEquiv.surjective b
  let D : V → B.Levi (InfiniteAdeles K) := fun t l =>
    kpInfiniteBlockScalar K (B.size l) (Multiplicative.ofAdd (t l))
  change ContDiff ℝ ∞ (fun t : V => InfiniteAdeleRing.ringEquiv_mixedSpace K
    (B.leviEmbedding (InfiniteAdeles K) (D t) (B.index i u) (B.index j v)))
  by_cases hij : i = j
  · subst j
    simp only [B.leviEmbedding_apply_same]
    change ContDiff ℝ ∞ (fun t : V => InfiniteAdeleRing.ringEquiv_mixedSpace K
      (Matrix.scalar (Fin (B.size i)) (PositiveRealIdeles.infiniteRealEmbedding K
        (Real.exp (t i / (B.size i * (Module.finrank ℚ K : ℝ))))) u v))
    by_cases huv : u = v
    · subst v
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      exact (smooth_real_embedding K).comp (Real.contDiff_exp.comp
        ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.div_const _))
    · simp only [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ huv]
      exact contDiff_const
  · simp only [B.leviEmbedding_apply_ne _ _ u v hij]
    exact contDiff_const

theorem continuous_kpInfiniteBlockSection : Continuous (kpInfiniteBlockSection K B) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (archimedeanGLCoordinates K n).toHomeomorph.isEmbedding.continuous_iff.mpr
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact (smooth_kpInfiniteBlockSection K B).continuous

/-- Actual Iwasawa factorization and block determinant splitting at infinity. -/
def kpInfiniteBlockFactorization : SplitCompactFactorization Q (standardInfiniteCompact K n)
    (kpInfiniteBlockHeight K B) where
  closed := B.isClosed_parabolic _
  compact := isCompact_standardInfiniteCompact K n
  factor g := by
    obtain ⟨b,k,h,hb,hk⟩ := PrimitiveAdelicHeight.exists_infinite_iwasawa K n g
    exact ⟨b,B.mem_parabolic_of_isUpperTriangular b hb,k,hk,h⟩
  continuous := continuous_kpInfiniteBlockHeight K B
  s := kpInfiniteBlockSection K B
  right := kpInfiniteBlockHeight_section K B
  continuous_s := continuous_kpInfiniteBlockSection K B

end Langlands.KazhdanPatterson

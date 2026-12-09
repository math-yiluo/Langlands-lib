import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussHeckeExtension
import Langlands.Global.Factors.HeckeEulerProduct

/-! # The absolute exponent of the quasicharacter of the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open scoped NumberField NNReal

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussHecke

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The absolute value of a Hecke character is a real power of the idele class norm. -/
theorem exists_norm_eq_ideleClass_rpow (ω : HeckeCharacter K) :
    ∃ a : ℝ, ∀ x : IdeleClasses K,
      ‖(ω x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ a := by
  classical
  let w : NumberField.InfinitePlace K := Classical.arbitrary _
  obtain ⟨j, hj⟩ := HeckeEulerProduct.exists_norm_ringHom w
  obtain ⟨b, hb⟩ := HeckeEulerProduct.exists_norm_infiniteComponent_ray ω j hj
  have hm : (0 : ℝ) < w.mult := by exact_mod_cast NumberField.InfinitePlace.mult_pos (w := w)
  refine ⟨b / w.mult, fun x => ?_⟩
  let q : ℝ := ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ)
  have hq : 0 < q :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.ideleClass K x).ne_zero)
  let t : ℝ := Real.log q / w.mult
  let y := infiniteClassInclusion K w (HeckeEulerProduct.ray j t)
  have ht : (w.mult : ℝ) * t = Real.log q := by
    dsimp [t]
    field_simp
  have hy : IdeleAbsoluteValue.ideleClass K y = IdeleAbsoluteValue.ideleClass K x := by
    apply Units.ext
    apply NNReal.eq
    change ((IdeleAbsoluteValue.ideleClass K y : ℝ≥0) : ℝ) = q
    dsimp only [y]
    rw [IdeleAbsoluteValue.coe_ideleClass_infiniteClassInclusion,
      HeckeEulerProduct.norm_ray j hj, ← Real.exp_nat_mul, ht, Real.exp_log hq]
  have hxy : IdeleAbsoluteValue.ideleClass K (x / y) = 1 := by
    rw [map_div, hy, div_self']
  have hunit := HeckeEulerProduct.norm_eq_one_of_ideleClass_eq_one ω hxy
  have hyp : ‖(ω y : ℂ)‖ = Real.exp (b * t) := hb t
  rw [map_div, Units.val_div_eq_div_val, norm_div, div_eq_one_iff_eq
    (norm_ne_zero_iff.mpr (ω y).ne_zero)] at hunit
  rw [hunit, hyp, Real.rpow_def_of_pos hq]
  congr 1
  dsimp [t]
  ring

theorem norm_finiteComponent_eq_rpow (ω : HeckeCharacter K) (t : ℝ)
    (ht : ∀ x : IdeleClasses K,
      ‖(ω x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ t)
    (v : FinitePlace K) (b : (FiniteCompletion K v)ˣ) :
    ‖(ω.finiteComponent v b : ℂ)‖ = ‖(b : FiniteCompletion K v)‖ ^ t := by
  change ‖(ω (finiteClassInclusion K v b) : ℂ)‖ = _
  rw [ht, IdeleAbsoluteValue.coe_ideleClass_finiteClassInclusion]

theorem norm_infiniteComponent_eq_rpow (ω : HeckeCharacter K) (t : ℝ)
    (ht : ∀ x : IdeleClasses K,
      ‖(ω x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ t)
    (w : InfinitePlace K) (c : (InfiniteCompletion K w)ˣ) :
    ‖(ω.infiniteComponent w c : ℂ)‖ = (‖(c : InfiniteCompletion K w)‖ ^ w.mult) ^ t := by
  change ‖(ω (infiniteClassInclusion K w c) : ℂ)‖ = _
  rw [ht, IdeleAbsoluteValue.coe_ideleClass_infiniteClassInclusion]

private theorem pow_rpow_div {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : (n : ℝ) ≠ 0) (t : ℝ) :
    (y ^ n) ^ (t / n) = y ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_div_cancel₀ t hn]

variable {S : Finset (FinitePlace K)} {n : ℕ}

/-- If `ω` is a Hecke extension of `φ` with `|ω| = |·|^t`, then `φ` has absolute exponent
`-t/n`. -/
theorem hasAbsoluteExponent_of_isHeckeExtension [NeZero n] (φ : KPGaussSeriesCharacter K S n)
    {ω : HeckeCharacter K} (hω : φ.IsHeckeExtension ω) (t : ℝ)
    (ht : ∀ x : IdeleClasses K,
      ‖(ω x : ℂ)‖ = ((IdeleAbsoluteValue.ideleClass K x : ℝ≥0) : ℝ) ^ t) :
    φ.HasAbsoluteExponent (-(t / n)) := by
  classical
  intro a
  choose b hb using fun v : ↥S => mem_unitsPow.mp (a.1 v).property
  choose c hc using fun w : InfinitePlace K => mem_unitsPow.mp (a.2 w).property
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ha : a = ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) :=
    Prod.ext (funext fun v => Subtype.ext (hb v).symm) (funext fun w => Subtype.ext (hc w).symm)
  rw [ha]
  have key : φ.localCharacter ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) =
      (∏ v : ↥S, ω.finiteComponent v.val (b v)) *
        ∏ w : InfinitePlace K, ω.infiniteComponent w (c w) :=
    (hω.2 b c).symm
  have hrhs : kpGaussLocalAbsoluteValue ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) =
      (∏ v : ↥S, ‖(b v : FiniteCompletion K v.val)‖ ^ n) *
        ∏ w : InfinitePlace K, (‖(c w : InfiniteCompletion K w)‖ ^ w.mult) ^ n := by
    rw [kpGaussLocalAbsoluteValue]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by simp [Units.val_pow_eq_pow_val, norm_pow]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
      simp [Units.val_pow_eq_pow_val, norm_pow]
  rw [key, hrhs, Units.val_mul, norm_mul, Units.coe_prod, Units.coe_prod, norm_prod, norm_prod,
    Real.rpow_eq_pow, neg_neg,
    Real.mul_rpow (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity),
    ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
    ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [norm_finiteComponent_eq_rpow ω t ht, pow_rpow_div (norm_nonneg _) hn]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [norm_infiniteComponent_eq_rpow ω t ht, pow_rpow_div (by positivity) hn]

open scoped Classical in
theorem kpGaussLocalAbsoluteValue_mulSingle (w : InfinitePlace K)
    (x : unitsPow (InfiniteCompletion K w) n) :
    kpGaussLocalAbsoluteValue ((1, Pi.mulSingle w x) : KPGaussLocalPowerGroup K S n) =
      ‖((x : (InfiniteCompletion K w)ˣ) : InfiniteCompletion K w)‖ ^ w.mult := by
  rw [kpGaussLocalAbsoluteValue]
  simp only [Pi.one_apply, OneMemClass.coe_one, Units.val_one,
    norm_one, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single w (fun w' _ hw' => by simp [Pi.mulSingle_eq_of_ne hw']) (by simp)]
  simp

/-- The absolute exponent of `φ` is unique. -/
theorem hasAbsoluteExponent_unique [NeZero n] (φ : KPGaussSeriesCharacter K S n) {σ₁ σ₂ : ℝ}
    (h₁ : φ.HasAbsoluteExponent σ₁) (h₂ : φ.HasAbsoluteExponent σ₂) : σ₁ = σ₂ := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨r, hr⟩ := HeckeEulerProduct.exists_norm_ringHom w
  let x : unitsPow (InfiniteCompletion K w) n :=
    ⟨HeckeEulerProduct.ray r 1 ^ n, mem_unitsPow.mpr ⟨_, rfl⟩⟩
  let a : KPGaussLocalPowerGroup K S n := (1, Pi.mulSingle w x)
  have hQ : kpGaussLocalAbsoluteValue a = (Real.exp 1 ^ n) ^ w.mult := by
    rw [kpGaussLocalAbsoluteValue_mulSingle]
    simp [x, Units.val_pow_eq_pow_val, norm_pow, HeckeEulerProduct.norm_ray r hr]
  have hQ1 : 1 < kpGaussLocalAbsoluteValue a := by
    rw [hQ]
    have he : 1 < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact one_lt_pow₀ (one_lt_pow₀ he (NeZero.ne n))
      (NumberField.InfinitePlace.mult_pos (w := w)).ne'
  have h := (h₁ a).symm.trans (h₂ a)
  have hlog := congrArg Real.log h
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.log_rpow (by linarith),
    Real.log_rpow (by linarith)] at hlog
  have hl : Real.log (kpGaussLocalAbsoluteValue a) ≠ 0 := (Real.log_pos hQ1).ne'
  have := mul_right_cancel₀ hl hlog
  linarith

/-- Existence and uniqueness of the absolute exponent of `φ`. -/
theorem existsUnique_hasAbsoluteExponent [NeZero n] [IsPrincipalIdealRing R[K, S]]
    (φ : KPGaussSeriesCharacter K S n) : ∃! σ : ℝ, φ.HasAbsoluteExponent σ := by
  obtain ⟨t, ht⟩ := exists_norm_eq_ideleClass_rpow (heckeExtension φ)
  exact ⟨-(t / n), hasAbsoluteExponent_of_isHeckeExtension φ (isHeckeExtension_heckeExtension φ) t ht,
    fun σ hσ => hasAbsoluteExponent_unique φ hσ
      (hasAbsoluteExponent_of_isHeckeExtension φ (isHeckeExtension_heckeExtension φ) t ht)⟩

end Langlands.KazhdanPatterson.KPRankTwoGaussHecke

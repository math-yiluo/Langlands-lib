import Langlands.BaseChange.CyclicPrincipalSeriesIntertwiningTail

/-!
# Truncation of the simple spherical integral

The integral over a ball is a finite sum of annular contributions. After
multiplication by the geometric denominator and addition of the annular
tail, it gives the spherical numerator at all parameter values.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries
open scoped NNReal ENNReal

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesSphericalTruncation

open CyclicPrincipalSeriesIntertwiningTail
open ComplexSpherical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)

local notation "O" => (𝒪[F] : Set F)
local notation "Q" => (q : ℂ)

/-- The root-coordinate ball of radius `v(ϖ)^(-n)`. -/
def rootBall (ϖ : Fˣ) (n : ℤ) : Set F :=
  {c | valuation F c ≤ valuation F (ϖ : F) ^ (-n)}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rootBall_eq_preimage_integer (n : ℤ) :
    rootBall ϖ n = (fun c : F => (ϖ : F) ^ n * c) ⁻¹' O := by
  ext c
  change valuation F c ≤ valuation F (ϖ : F) ^ (-n) ↔
    valuation F ((ϖ : F) ^ n * c) ≤ 1
  rw [map_mul, map_zpow₀, zpow_neg, ← one_div,
    le_div_iff₀ (zpow_pos (Iwasawa.valuation_pos (valuation F) ϖ) n),
    mul_comm (valuation F c)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem rootBall_zero : rootBall ϖ 0 = O := by
  rw [rootBall_eq_preimage_integer]
  simp

theorem isOpen_rootBall (n : ℤ) : IsOpen (rootBall ϖ n) := by
  rw [rootBall_eq_preimage_integer]
  exact (Valuation.isOpen_integer (v := valuation F)).preimage (continuous_const.mul continuous_id)

theorem isCompact_rootBall (n : ℤ) : IsCompact (rootBall ϖ n) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem mem_rootBall_of_valuation {c : F} {e : ℤ}
    (he : valuation F c = valuation F (ϖ : F) ^ e) (n : ℤ) :
    c ∈ rootBall ϖ n ↔ 0 ≤ n + e := by
  change valuation F c ≤ valuation F (ϖ : F) ^ (-n) ↔ _
  rw [he, zpow_le_zpow_iff_right_of_lt_one₀ (Iwasawa.valuation_pos (valuation F) ϖ) hϖ.1]
  omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem zero_mem_rootBall (n : ℤ) : (0 : F) ∈ rootBall ϖ n := by
  change valuation F 0 ≤ _
  rw [map_zero]
  exact zero_le

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem rootBall_mono : Monotone (rootBall ϖ) := by
  intro a b hab c hc
  by_cases hc₀ : c = 0
  · subst c
    exact zero_mem_rootBall b
  obtain ⟨e, he⟩ := hϖ.2 c hc₀
  rw [mem_rootBall_of_valuation hϖ he] at hc ⊢
  omega

variable [MeasurableSpace F] [BorelSpace F]

include hq in
theorem measureReal_rootBall (hord : FML.ord F (ϖ : F) = 1)
    (μ : Measure F) [μ.IsAddHaarMeasure] (n : ℕ) :
    (μ.real (rootBall ϖ n) : ℂ) = Q ^ n * (μ.real O : ℂ) := by
  have ho : MeasurableSet O := (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hm : Measurable (fun c : F => (ϖ : F) ^ n * c) :=
    (continuous_const.mul continuous_id).measurable
  have hqNat : q = LocalField.residueCardinality F := hq
  rw [rootBall_eq_preimage_integer, zpow_natCast,
    measureReal_def, ← Measure.map_apply hm ho,
    BaseChange.map_mul_residueAbsolute F μ _ (pow_ne_zero n ϖ.ne_zero),
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    PositiveSpherical.residueAbsoluteNNReal_pow_inv hord]
  simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    PositiveSpherical.residueUnit_val, ← hqNat]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem spherical_on_shell (hord : FML.ord F (ϖ : F) = 1)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (n : ℕ) :
    Set.EqOn (fun c => value hϖ m (sphericalSection hϖ m hq z)
      (simpleRootPoint (by omega : i ≠ j) c))
      (fun _ => (Q⁻¹ * ((z i / z j : ℂˣ) : ℂ)) ^ (n + 1))
      (rootBall ϖ ((n + 1 : ℕ) : ℤ) \ rootBall ϖ n) := by
  intro c hc
  have hc₀ : c ≠ 0 := fun h => hc.2 (h ▸ zero_mem_rootBall n)
  obtain ⟨e, he⟩ := hϖ.2 c hc₀
  have h1 := (mem_rootBall_of_valuation hϖ he ((n + 1 : ℕ) : ℤ)).mp hc.1
  have h2 := mt (mem_rootBall_of_valuation hϖ he n).mpr hc.2
  have hu : valuation F ((ϖ : F) ^ (n + 1) * c) = 1 := by
    rw [map_mul, map_pow, he, ← zpow_natCast,
      ← zpow_add₀ (Iwasawa.valuation_pos (valuation F) ϖ).ne',
      show ((n + 1 : ℕ) : ℤ) + e = 0 by omega, zpow_zero]
  let χ := principalSeriesExponentCharacter hϖ hq z
  let lam : Fin (m + 1) → ℤ := Pi.single i 1 - Pi.single j 1
  have hχ : (χ (Multiplicative.ofAdd lam) : ℂ) * Q = ((z i / z j : ℂˣ) : ℂ) := by
    have h := congrArg Units.val (rootValue_principalSeriesExponentCharacter hϖ hq z i j)
    have hd : (j.val : ℤ) - (i.val : ℤ) = 1 := by omega
    have hqNat : q = LocalField.residueCardinality F := hq
    simpa only [rootValue, hd, zpow_one, Units.val_mul, coe_positiveUnitsToComplex,
      PositiveSpherical.residueUnit_val, NNReal.coe_natCast, ← hqNat, Complex.ofReal_natCast,
      χ, lam] using h
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr (residueCardinality_pos hq).ne'
  have hcoef : (χ (Multiplicative.ofAdd lam) : ℂ) = Q⁻¹ * ((z i / z j : ℂˣ) : ℂ) := by
    rw [← hχ, mul_comm _ Q, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
  change value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint (by omega : i ≠ j) c) = _
  rw [sphericalSection_eq_spherical hϖ hq z hord]
  change (χ (Multiplicative.ofAdd (PositiveSpherical.iwasawaExponent hord
    ((permutation (m + 1) F (simpleReflection i j))⁻¹ *
      PositiveSpherical.transvectionUnit i j (by omega : i ≠ j) c))) : ℂ) = _
  rw [iwasawaExponent_simpleReflection hord hij.symm c hc₀ _ hu,
    ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, hcoef]

/-- The truncated spherical integral, multiplied by `1-a`, plus the tail
term gives `vol(O) * (1-q⁻¹*a)` at every parameter value. -/
theorem spherical_truncation (hord : FML.ord F (ϖ : F) = 1)
    (μ : Measure F) [μ.IsAddHaarMeasure] {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (n : ℕ) :
    let a : ℂ := (z i / z j : ℂˣ)
    (1 - a) * (∫ c in rootBall ϖ n, value hϖ m (sphericalSection hϖ m hq z)
        (simpleRootPoint (by omega : i ≠ j) c) ∂μ) +
      (μ.real O : ℂ) * (1 - Q⁻¹) * a ^ (n + 1) =
    (μ.real O : ℂ) * (1 - Q⁻¹ * a) := by
  let a : ℂ := (z i / z j : ℂˣ)
  let M : ℂ := μ.real O
  let f (c : F) := value hϖ m (sphericalSection hϖ m hq z)
    (simpleRootPoint (by omega : i ≠ j) c)
  change (1 - a) * (∫ c in rootBall ϖ n, f c ∂μ) + M * (1 - Q⁻¹) * a ^ (n + 1) = _
  have hcont : Continuous f := by
    have hf := continuous_spherical hord (principalSeriesExponentCharacter hϖ hq z)
    have hr : Continuous (simpleRootPoint (F := F) (by omega : i ≠ j)) :=
      continuous_const.mul (continuous_transvectionUnit i j (by omega))
    simpa only [f, sphericalSection_eq_spherical hϖ hq z hord, Function.comp_def] using hf.comp hr
  have hB (k : ℕ) : MeasurableSet (rootBall ϖ k) :=
    (isOpen_rootBall (ϖ := ϖ) k).measurableSet
  have hI (k : ℕ) : IntegrableOn f (rootBall ϖ k) μ :=
    hcont.continuousOn.integrableOn_compact (isCompact_rootBall k)
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr (residueCardinality_pos hq).ne'
  induction n with
  | zero =>
    have hO : Set.EqOn f (fun _ => (1 : ℂ)) O := by
      intro c hc
      have hne : i ≠ j := by omega
      have hu := (CyclicIwahoriSimpleCosets.integralTransvection hne ⟨c, hc⟩).property
      apply sphericalSection_integral
      exact mul_mem (inv_mem (AffineGeneric.permutation_mem_integralSubgroup _)) hu
    rw [Nat.cast_zero, rootBall_zero, setIntegral_congr_fun
      (Valuation.isOpen_integer (v := valuation F)).measurableSet hO,
      integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]
    change (1 - a) * M + M * (1 - Q⁻¹) * a ^ 1 = _
    ring
  | succ k ih =>
    let S := rootBall ϖ ((k + 1 : ℕ) : ℤ) \ rootBall ϖ k
    have hsubset : rootBall ϖ k ⊆ rootBall ϖ ((k + 1 : ℕ) : ℤ) :=
      rootBall_mono hϖ (by omega)
    have hS : MeasurableSet S := (hB (k + 1)).diff (hB k)
    have hSfin : μ (rootBall ϖ ((k + 1 : ℕ) : ℤ)) ≠ ⊤ :=
      (isCompact_rootBall _).measure_lt_top.ne
    have hshell : (∫ c in S, f c ∂μ) = M * (1 - Q⁻¹) * a ^ (k + 1) := by
      have hm : μ.real S = μ.real (rootBall ϖ ((k + 1 : ℕ) : ℤ)) - μ.real (rootBall ϖ k) :=
        measureReal_sdiff hsubset (hB k) hSfin
      rw [setIntegral_congr_fun hS (spherical_on_shell hϖ hq z hord hij k),
        integral_const, measureReal_restrict_apply_univ, Complex.real_smul, hm,
        Complex.ofReal_sub, measureReal_rootBall hq hord μ, measureReal_rootBall hq hord μ, mul_pow]
      change (Q ^ (k + 1) * M - Q ^ k * M) * (Q⁻¹ ^ (k + 1) * a ^ (k + 1)) = _
      simp only [pow_succ, inv_pow]
      field_simp
    have hunion : rootBall ϖ k ∪ S = rootBall ϖ ((k + 1 : ℕ) : ℤ) := by
      ext c
      constructor
      · rintro (hc | hc)
        · exact hsubset hc
        · exact hc.1
      · intro hc
        by_cases hc' : c ∈ rootBall ϖ k
        · exact Or.inl hc'
        · exact Or.inr ⟨hc, hc'⟩
    have hdis : Disjoint (rootBall ϖ k) S :=
      Set.disjoint_left.mpr fun _ hc hd => hd.2 hc
    have hstep : (∫ c in rootBall ϖ ((k + 1 : ℕ) : ℤ), f c ∂μ) =
        (∫ c in rootBall ϖ k, f c ∂μ) + M * (1 - Q⁻¹) * a ^ (k + 1) := by
      rw [← hunion, setIntegral_union hdis hS (hI k) ((hI (k + 1)).mono_set Set.sdiff_subset), hshell]
    rw [hstep, ← ih, pow_succ a (k + 1)]
    ring

end Langlands.BaseChange.CyclicPrincipalSeriesSphericalTruncation

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIntertwiningTail CyclicPrincipalSeriesSphericalTruncation

/-- The finite spherical integral and its geometric tail reconstruct the
numerator of the simple spherical factor. -/
def CyclicPrincipalSeriesSphericalTruncationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (μ : Measure F) [μ.IsAddHaarMeasure] (i j : Fin (m + 1)) (hij : j.val = i.val + 1) (n : ℕ),
    let a : ℂ := (z i / z j : ℂˣ)
    let M : ℂ := μ.real ((valuation F).integer : Set F)
    (1 - a) * (∫ c in rootBall ϖ n, value hϖ m (sphericalSection hϖ m hq z)
        (simpleRootPoint (by omega : i ≠ j) c) ∂μ) +
      M * (1 - (q : ℂ)⁻¹) * a ^ (n + 1) = M * (1 - (q : ℂ)⁻¹ * a)

theorem cyclicPrincipalSeriesSphericalTruncation :
    CyclicPrincipalSeriesSphericalTruncationStatement.{u} := by
  intro F _ _ _ _ _ _ m ϖ hϖ hord q hq z μ _ i j hij n
  exact spherical_truncation hϖ hq z hord μ hij n

end Langlands.BaseChange

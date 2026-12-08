import Langlands.BaseChange.CyclicPrincipalSeriesSimpleBorelChange
import Langlands.BaseChange.CyclicPrincipalSeriesSphericalTruncation
import Langlands.Representation.Jacquet.SlopeDiscriminant

/-!
# Covariance of the regularized simple numerator

Subtracting the spherical tail gives an integral with compact support.
The spherical truncation identity rewrites its regularized numerator on
a sufficiently large ball. Affine change of variables on those balls
proves covariance for the permuted Borel character.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries
open scoped NNReal ENNReal

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesSimpleNumerator

open CyclicPrincipalSeriesIntertwiningTail CyclicPrincipalSeriesSimpleBorelChange
open CyclicPrincipalSeriesSphericalTruncation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) {z : Fin (m + 1) → ℂˣ}

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "O" => (𝒪[F] : Set F)
local notation "Q" => (q : ℂ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem exists_mem_rootBall (c : F) : ∃ n : ℕ, c ∈ rootBall ϖ n := by
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero, rootBall_zero, hc]
    exact zero_mem _
  obtain ⟨e, he⟩ := hϖ.2 c hc
  refine ⟨(-e).toNat, ?_⟩
  change valuation F c ≤ valuation F (ϖ : F) ^ (-(((-e).toNat : ℕ) : ℤ))
  rw [he, zpow_le_zpow_iff_right_of_lt_one₀ (Iwasawa.valuation_pos (valuation F) ϖ) hϖ.1]
  omega

include hϖ in
private theorem exists_subset_rootBall {K : Set F} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ rootBall ϖ n := by
  have hcov : K ⊆ ⋃ n : ℕ, rootBall ϖ n := by
    intro x _
    exact Set.mem_iUnion.mpr (exists_mem_rootBall hϖ x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n : ℕ => rootBall ϖ n)
    (fun n => isOpen_rootBall n) hcov
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hns, hnx⟩ := Set.mem_iUnion.mp hn
  have hnle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  exact rootBall_mono hϖ (by exact_mod_cast hnle) hnx

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem mul_mem_rootBall_iff (d : Fˣ) (n : ℤ) (t : F) :
    (d : F) * t ∈ rootBall ϖ (n - ord hϖ d) ↔ t ∈ rootBall ϖ n := by
  let v := valuation F
  change v ((d : F) * t) ≤ v (ϖ : F) ^ (-(n - ord hϖ d)) ↔
    v t ≤ v (ϖ : F) ^ (-n)
  have hv := Iwasawa.valuation_pos (valuation F) ϖ
  rw [map_mul, valuation_eq_pow_ord hϖ d, show -(n - ord hϖ d) = ord hϖ d + (-n) by ring,
    zpow_add₀ hv.ne', mul_le_mul_iff_right₀ (zpow_pos hv _)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem add_mem_rootBall_iff {n : ℤ} {s : F} (hs : s ∈ rootBall ϖ n) (t : F) :
    t + s ∈ rootBall ϖ n ↔ t ∈ rootBall ϖ n := by
  rw [rootBall_eq_preimage_integer] at hs ⊢
  change (ϖ : F) ^ n * s ∈ (valuation F).integer at hs
  change (ϖ : F) ^ n * (t + s) ∈ (valuation F).integer ↔ (ϖ : F) ^ n * t ∈ (valuation F).integer
  rw [mul_add]
  refine ⟨fun h => ?_, fun h => add_mem h hs⟩
  convert sub_mem h hs using 1
  abel

include hϖ hq in
private theorem inverse_residueAbsolute (hord : FML.ord F (ϖ : F) = 1) (d : Fˣ) :
    (((((BaseChange.residueAbsoluteNNReal F (d : F))⁻¹ : ℝ≥0) : ℝ) : ℂ)) =
      Q ^ ord hϖ d := by
  have hl : BaseChange.residueAbsoluteNNReal F (d : F) =
      BaseChange.residueAbsoluteNNReal F ((ϖ ^ ord hϖ d : Fˣ) : F) := by
    apply NNReal.eq
    apply Langlands.Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq
    rw [valuation_eq_pow_ord hϖ d, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hqNat : q = LocalField.residueCardinality F := hq
  rw [hl, PositiveSpherical.residueAbsoluteNNReal_zpow_inv hord]
  simp only [Units.val_zpow_eq_zpow_val, PositiveSpherical.residueUnit_val, ← hqNat,
    NNReal.coe_zpow, NNReal.coe_natCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

variable [MeasurableSpace F] [BorelSpace F]
  (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]

include hϖ hq hord in
/-- The Haar mass of a root ball at any integral radius. -/
theorem measureReal_rootBall_zpow (n : ℤ) :
    (μ.real (rootBall ϖ n) : ℂ) = Q ^ n * (μ.real O : ℂ) := by
  have ho : MeasurableSet O := (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hm : Measurable (fun t : F => (ϖ : F) ^ n * t) :=
    (continuous_const.mul continuous_id).measurable
  rw [rootBall_eq_preimage_integer, measureReal_def, ← Measure.map_apply hm ho,
    BaseChange.map_mul_residueAbsolute F μ _ (zpow_ne_zero _ ϖ.ne_zero), Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul,
    ← Units.val_zpow_eq_zpow_val, inverse_residueAbsolute hϖ hq hord]
  simp only [ord_zpow, ord_uniformizer, mul_one, measureReal_def]

include hϖ hq hord in
private theorem integralOn_rootBall_affine (d : Fˣ) {n k : ℤ} (hk : k = n - ord hϖ d)
    {s : F} (hs : s ∈ rootBall ϖ k) (f : F → ℂ) :
    (∫ t in rootBall ϖ n, f ((d : F) * t + s) ∂μ) =
      Q ^ ord hϖ d * (∫ t in rootBall ϖ k, f t ∂μ) := by
  subst k
  let D := rootBall ϖ (n - ord hϖ d)
  have hmem (t : F) : (d : F) * t + s ∈ D ↔ t ∈ rootBall ϖ n :=
    (add_mem_rootBall_iff hs _).trans (mul_mem_rootBall_iff hϖ d n t)
  rw [← integral_indicator (isOpen_rootBall n).measurableSet,
    ← integral_indicator (isOpen_rootBall (n - ord hϖ d)).measurableSet]
  have he : Set.indicator (rootBall ϖ n) (fun t => f ((d : F) * t + s)) =
      fun t => D.indicator f ((d : F) * t + s) := by
    funext t
    by_cases ht : t ∈ rootBall ϖ n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hmem t).mpr ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt (hmem t).mp ht)]
  rw [he, Langlands.KazhdanPatterson.integral_mul_left_scaling μ
    (fun t => D.indicator f (t + s)) d.ne_zero, inverse_residueAbsolute hϖ hq hord]
  rw [show (fun t => D.indicator f (t + s)) = fun t => D.indicator f (s + t) from
    funext fun t => by rw [add_comm], integral_add_left_eq_self]

/-- Multiply the simple integral by its geometric denominator, interpreting
the spherical tail by its numerator and integrating the compact remainder. -/
def simpleNumerator (μ : Measure F) {i j : Fin (m + 1)} (hne : i ≠ j)
    (f : PrincipalSeries hϖ m hq z) (g : G) : ℂ :=
  let a : ℂ := (z i / z j : ℂˣ)
  (μ.real O : ℂ) * (1 - Q⁻¹ * a) * value hϖ m f g +
    (1 - a) * ∫ t, simpleCorrection hϖ hq hne f g t ∂μ

include hord in
private theorem simpleNumerator_truncation {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) (g : G) (n : ℕ)
    (hn : tsupport (simpleCorrection hϖ hq (by omega : i ≠ j) f g) ⊆ rootBall ϖ n) :
    let a : ℂ := (z i / z j : ℂˣ)
    simpleNumerator hϖ hq μ (by omega : i ≠ j) f g =
      (1 - a) * (∫ t in rootBall ϖ n, value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * g) ∂μ) +
        (μ.real O : ℂ) * (1 - Q⁻¹) * a ^ (n + 1) * value hϖ m f g := by
  let a : ℂ := (z i / z j : ℂˣ)
  let M : ℂ := μ.real O
  let φ (t : F) := value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint (by omega : i ≠ j) t)
  let Δ := simpleCorrection hϖ hq (by omega : i ≠ j) f g
  let D := rootBall ϖ n
  let x := value hϖ m f g
  have hφcont : Continuous φ := by
    have hf := ComplexSpherical.continuous_spherical hord
      (ComplexSpherical.principalSeriesExponentCharacter hϖ hq z)
    have hr : Continuous (simpleRootPoint (F := F) (by omega : i ≠ j)) :=
      continuous_const.mul (continuous_transvectionUnit i j (by omega))
    simpa only [φ, ComplexSpherical.sphericalSection_eq_spherical hϖ hq z hord, Function.comp_def]
      using hf.comp hr
  have hφ : IntegrableOn φ D μ := hφcont.continuousOn.integrableOn_compact (isCompact_rootBall _)
  have hΔ : IntegrableOn Δ D μ := (integrable_simpleCorrection hϖ hq μ hij f g).integrableOn
  have hInt : (∫ t in D, Δ t ∂μ) = ∫ t, Δ t ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra ht₀
    exact ht (hn (subset_tsupport _ ht₀))
  have hsplit : (∫ t in D, value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * g) ∂μ) =
      (∫ t, Δ t ∂μ) + x * ∫ t in D, φ t ∂μ := by
    rw [show (fun t => value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * g)) =
      fun t => Δ t + x * φ t from funext fun t => by simp [Δ, φ, x, simpleCorrection],
      integral_add hΔ (hφ.const_mul x), integral_const_mul, hInt]
  have hφtr : (1 - a) * (∫ t in D, φ t ∂μ) + M * (1 - Q⁻¹) * a ^ (n + 1) =
      M * (1 - Q⁻¹ * a) := spherical_truncation hϖ hq z hord μ hij n
  change M * (1 - Q⁻¹ * a) * x + (1 - a) * (∫ t, Δ t ∂μ) = _
  rw [hsplit, ← hφtr]
  ring

include hord in
private theorem integralOn_simpleRoot_mul_borel {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (b : B) (f : PrincipalSeries hϖ m hq z) (g : G) {n k : ℤ}
    (hk : k = n - ord hϖ (rootScale i j b)) (hs : rootShift i j b ∈ rootBall ϖ k) :
    (∫ t in rootBall ϖ n, value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * (b.val * g)) ∂μ) =
      (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) *
        (∫ t in rootBall ϖ k, value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * g) ∂μ) := by
  let e := ord hϖ (rootScale i j b)
  let χ := (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ)
  let H (t : F) := value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * g)
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr (residueCardinality_pos hq).ne'
  have hval (t : F) : value hϖ m f (simpleRootPoint (by omega : i ≠ j) t * (b.val * g)) =
      ((Q ^ e)⁻¹ * χ) * H ((rootScale i j b : F) * t + rootShift i j b) := by
    obtain ⟨c, hc, he⟩ := exists_mul_simpleRootPoint hij b t
    have hχ : χ = Q ^ e * (normalizedCharacter hϖ m hq z c : ℂ) :=
      normalizedCharacter_swap_diagonal hϖ hq z hij b c hc
    rw [← mul_assoc, he, mul_assoc, covariance, ← normalizedCharacter_apply, hχ, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ hQ), one_mul]
  simp_rw [hval]
  rw [integral_const_mul, integralOn_rootBall_affine hϖ hq hord μ _ hk hs H]
  change ((Q ^ e)⁻¹ * χ) * (Q ^ e * _) = χ * _
  rw [← mul_assoc, mul_right_comm (Q ^ e)⁻¹ χ, inv_mul_cancel₀ (zpow_ne_zero _ hQ), one_mul]

include hord in
/-- The regularized numerator has the Borel covariance of the principal
series with permuted parameters. -/
theorem simpleNumerator_covariant {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) (b : B) (g : G) :
    simpleNumerator hϖ hq μ (by omega : i ≠ j) f (b.val * g) =
      (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) *
        simpleNumerator hϖ hq μ (by omega : i ≠ j) f g := by
  have hne : i ≠ j := by omega
  obtain ⟨n₀, hn₀⟩ := exists_subset_rootBall hϖ
    (hasCompactSupport_simpleCorrection hϖ hq hij f (b.val * g))
  obtain ⟨k₀, hk₀⟩ := exists_subset_rootBall hϖ
    (hasCompactSupport_simpleCorrection hϖ hq hij f g)
  obtain ⟨k₁, hk₁⟩ := exists_mem_rootBall hϖ (rootShift i j b)
  let e := ord hϖ (rootScale i j b)
  let k := k₀ + k₁ + n₀ + e.natAbs
  let n := ((k : ℤ) + e).toNat
  have hnonneg (x : ℤ) : 0 ≤ (x.natAbs : ℤ) + x := by omega
  have hk : (k : ℤ) + e ≥ n₀ := by
    calc
      (n₀ : ℤ) ≤ ((k₀ + k₁ + n₀ : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left n₀ (k₀ + k₁)
      _ ≤ ((k₀ + k₁ + n₀ : ℕ) : ℤ) + ((e.natAbs : ℤ) + e) := le_add_of_nonneg_right (hnonneg e)
      _ = (k : ℤ) + e := by
        dsimp only [k]
        push_cast
        ring
  have hn : (n : ℤ) = (k : ℤ) + e := Int.toNat_of_nonneg (by omega)
  have hleft := hn₀.trans (rootBall_mono hϖ (show (n₀ : ℤ) ≤ n by omega))
  have hk₀k : k₀ ≤ k := by
    change k₀ ≤ k₀ + k₁ + n₀ + e.natAbs
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hk₁k : k₁ ≤ k := by
    change k₁ ≤ k₀ + k₁ + n₀ + e.natAbs
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hright := hk₀.trans (rootBall_mono hϖ (show (k₀ : ℤ) ≤ k by exact_mod_cast hk₀k))
  have hs : rootShift i j b ∈ rootBall ϖ k :=
    rootBall_mono hϖ (show (k₁ : ℤ) ≤ k by exact_mod_cast hk₁k) hk₁
  rw [simpleNumerator_truncation hϖ hq hord μ hij f (b.val * g) n hleft,
    simpleNumerator_truncation hϖ hq hord μ hij f g k hright]
  have hvar : (k : ℤ) = (n : ℤ) - ord hϖ (rootScale i j b) := by change _ = _ - e; omega
  rw [integralOn_simpleRoot_mul_borel hϖ hq hord μ hij b f g hvar hs,
    covariance, ← normalizedCharacter_apply, normalizedCharacter_source_ratio hϖ hq z hne b,
    Units.val_mul, Units.val_zpow_eq_zpow_val]
  let a : ℂ := (z i / z j : ℂˣ)
  have ha : a ≠ 0 := (z i / z j).ne_zero
  have hpow : a ^ (n + 1) * a ^ (-e) = a ^ (k + 1) := by
    rw [← zpow_natCast a (n + 1), ← zpow_natCast a (k + 1), ← zpow_add₀ ha]
    congr 1
    omega
  let χ := (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ)
  let x := value hϖ m f g
  have htail : a ^ (n + 1) * (a ^ (-e) * χ * x) = χ * (a ^ (k + 1) * x) := by
    calc
      _ = χ * ((a ^ (n + 1) * a ^ (-e)) * x) := by ring
      _ = _ := by rw [hpow]
  rw [mul_assoc ((μ.real O : ℂ) * (1 - Q⁻¹)), htail]
  ring

end Langlands.BaseChange.CyclicPrincipalSeriesSimpleNumerator

namespace Langlands.BaseChange

open CyclicPrincipalSeriesSimpleNumerator

/-- The compactly regularized simple numerator has the Weyl-translated
Borel covariance on the actual induced-function space. -/
def CyclicPrincipalSeriesSimpleNumeratorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (μ : Measure F) [μ.IsAddHaarMeasure] (i j : Fin (m + 1)) (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) (b : upperTriangularSubgroup (m + 1) F)
    (g : GeneralLinear (m + 1) F),
    simpleNumerator hϖ hq μ (by omega : i ≠ j) f (b.val * g) =
      (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) *
        simpleNumerator hϖ hq μ (by omega : i ≠ j) f g

theorem cyclicPrincipalSeriesSimpleNumerator : CyclicPrincipalSeriesSimpleNumeratorStatement.{u} := by
  intro F _ _ _ _ _ _ m ϖ hϖ hord q hq z μ _ i j hij f b g
  exact simpleNumerator_covariant hϖ hq hord μ hij f b g

end Langlands.BaseChange

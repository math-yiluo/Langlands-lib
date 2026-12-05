import Langlands.HarmonicAnalysis.UnitConjugation.CartanGapCancellation
import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarUnitSize

/-! # A quantitative quotient cutoff for compact Cartan averages -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open IdempotentCentralizer MeasureTheory QuotientIntegration Set

universe u v w

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsModuleTopology F A] [IsUltrametricDist A] [MeasurableSpace A] [BorelSpace A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

local notation "Q" => (Aˣ ⧸ Subgroup.center Aˣ)
local notation "L" y => max 1 ‖adjointEta F y‖⁻¹

/-- Support of a compact average is bounded polynomially in the reciprocal
discriminant and the size of an initial conjugating unit. -/
def CartanAverageSupportStatement : Prop :=
  have := ‹ProperSpace F›;
  have := ‹IsModuleTopology F A›;
  have := ‹IsUltrametricDist A›;
  have := ‹BorelSpace A›;
  ∀ (π : Fˣ), 1 < ‖(π : F)‖ →
  ∀ (Y : Set A), IsCompact Y → ∀ (f : SchwartzBruhat A),
  ∀ (C₀ : ℝ) (n₀ : ℕ), 1 ≤ C₀ →
    (∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
      ∀ a : Aˣ, f (conjugationHomeomorph a y) ≠ 0 →
        ∃ (c : Aˣ) (n : I → ℤ), Langlands.Archimedean.unitHeight c ≤ C₀ * (L y) ^ n₀ ∧
          a = c * idempotentScalarUnits F hp (fun i => π ^ n i)) →
    (∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
      ∀ (e : A) (he : IsIdempotentElem e), e ∉ Subalgebra.center F A →
      ∀ (v : Subalgebra.centralizer F (Set.singleton e)), (v : A) = y →
      ∀ (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure] (d : Aˣ),
        (∫ z : offDiagonalCorner F e,
          f (conjugationHomeomorph (d * (upperCornerUnit F he z)⁻¹) (v : A)) ∂μ) = 0) →
    ∃ K : OpenSubgroup Aˣ, IsCompact (K : Set Aˣ) ∧
      (∀ u : Aˣ, u ∈ K → ‖(u : A) - 1‖ ≤ 1) ∧
      ∃ (C : ℝ) (N M : ℕ), 1 ≤ C ∧
        ∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
        ∀ w : Aˣ, ∃ H : OpenSubgroup Aˣ, IsCompact (H : Set Aˣ) ∧
          (∀ k : H, w * (k : Aˣ) * w⁻¹ ∈ K) ∧
          ∀ [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
            (ν : Measure H) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant],
            ∀ x : Aˣ, (∫ k : H, f (conjugationHomeomorph (x * w * (k : Aˣ)) y) ∂ν) ≠ 0 →
              (x : Q) ∈
                QuotientGroup.mk '' unitNormCutoff (C * (L y) ^ N * Langlands.Archimedean.unitHeight w ^ M)

/-- The compact group in the Cartan support estimate can be chosen inside a
prescribed open neighborhood of the identity. -/
def CartanAverageSupportInStatement : Prop :=
  have := ‹ProperSpace F›;
  have := ‹IsModuleTopology F A›;
  have := ‹IsUltrametricDist A›;
  have := ‹BorelSpace A›;
  ∀ (V : Set Aˣ), IsOpen V → (1 : Aˣ) ∈ V →
  ∀ (π : Fˣ), 1 < ‖(π : F)‖ →
  ∀ (Y : Set A), IsCompact Y → ∀ (f : SchwartzBruhat A),
  ∀ (C₀ : ℝ) (n₀ : ℕ), 1 ≤ C₀ →
    (∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
      ∀ a : Aˣ, f (conjugationHomeomorph a y) ≠ 0 →
        ∃ (c : Aˣ) (n : I → ℤ), Langlands.Archimedean.unitHeight c ≤ C₀ * (L y) ^ n₀ ∧
          a = c * idempotentScalarUnits F hp (fun i => π ^ n i)) →
    (∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
      ∀ (e : A) (he : IsIdempotentElem e), e ∉ Subalgebra.center F A →
      ∀ (v : Subalgebra.centralizer F (Set.singleton e)), (v : A) = y →
      ∀ (μ : Measure (offDiagonalCorner F e)) [μ.IsAddHaarMeasure] (d : Aˣ),
        (∫ z : offDiagonalCorner F e,
          f (conjugationHomeomorph (d * (upperCornerUnit F he z)⁻¹) (v : A)) ∂μ) = 0) →
    ∃ K : OpenSubgroup Aˣ, IsCompact (K : Set Aˣ) ∧ (K : Set Aˣ) ⊆ V ∧
      (∀ u : Aˣ, u ∈ K → ‖(u : A) - 1‖ ≤ 1) ∧
      ∃ (C : ℝ) (N M : ℕ), 1 ≤ C ∧
        ∀ y ∈ Y, y ∈ regularSet F A → (∀ i, Commute (p i) y) →
        ∀ w : Aˣ, ∃ H : OpenSubgroup Aˣ, IsCompact (H : Set Aˣ) ∧
          (∀ k : H, w * (k : Aˣ) * w⁻¹ ∈ K) ∧
          ∀ [CompactSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
            (ν : Measure H) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant],
            ∀ x : Aˣ, (∫ k : H, f (conjugationHomeomorph (x * w * (k : Aˣ)) y) ∂ν) ≠ 0 →
              (x : Q) ∈
                QuotientGroup.mk '' unitNormCutoff (C * (L y) ^ N * Langlands.Archimedean.unitHeight w ^ M)

theorem cartanAverageSupportIn : CartanAverageSupportInStatement F hp := by
  intro V hV hVOne π hπ Y hY f C₀ n₀ hC₀ hFactor hCusp
  have : ProperSpace A := FiniteDimensional.proper F A
  have : CompleteSpace A := inferInstance
  obtain ⟨U, hU, hOne, hGap⟩ := cartanGapCancellation F hp Y hY f
  obtain ⟨ρ, hρ, hρ₁, hAffine⟩ :=
    affineUnitNormCutoff F (A := A) (U ∩ V) (hU.inter hV) ⟨hOne, hVOne⟩
  obtain ⟨K, hK, hKUV, hKmem⟩ := hAffine ρ hρ le_rfl
  obtain ⟨B, hB, hCancel⟩ := hGap (K : Set Aˣ) hK (hKUV.trans inter_subset_left)
  obtain ⟨P, hP, hPowerSize⟩ := cartanScalarUnitSize F hp
  let d := Fintype.card I
  let q := ‖(π : F)‖
  let R₀ := max 1 (‖(1 : A)‖ + 1)
  let T := B * C₀ ^ 2 / ρ
  have hq : 1 ≤ q := hπ.le
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hT : 1 ≤ T := (le_div_iff₀ hρ).2 <| by
    simpa only [one_mul] using hρ₁.trans (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hC₀))
  let C := C₀ * P * (q * T) ^ d * R₀
  let N := n₀ + (2 * n₀ + 1) * d
  let M := 2 * d + 1
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₀ hP)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hq hT))) hR₀
  refine ⟨K, hK, hKUV.trans inter_subset_right,
    fun u hu => ((hKmem u).1 hu).trans hρ₁, C, N, M, hC, ?_⟩
  intro y hy hyReg hpy w
  let W := Langlands.Archimedean.unitHeight w
  have hW : 1 ≤ W := Langlands.Archimedean.one_le_unitHeight w
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  let r := ρ / W ^ 2
  have hr : 0 < r := div_pos hρ (pow_pos hW0 _)
  have hrρ : r ≤ ρ := div_le_self hρ.le (one_le_pow₀ hW)
  have hMulRadius : W ^ 2 * r = ρ := by
    dsimp only [r]
    field_simp [hW0.ne']
  obtain ⟨H, hH, _, hHmem⟩ := hAffine r hr hrρ
  have hHK : (H : Set Aˣ) ⊆ K := fun k hk =>
    (hKmem k).2 (((hHmem k).1 hk).trans hrρ)
  have hConj (k : H) : w * (k : Aˣ) * w⁻¹ ∈ K := by
    have hEq : (w * (k : Aˣ) * w⁻¹ : Aˣ).val - 1 =
        (w : A) * ((k : Aˣ).val - 1) * ((w⁻¹ : Aˣ) : A) := by
      simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    apply (hKmem _).2
    rw [hEq]
    exact (norm_conj_le_unitSize_sq w _).trans <|
      (mul_le_mul_of_nonneg_left ((hHmem k).1 k.property) (sq_nonneg W)).trans_eq hMulRadius
  refine ⟨H, hH, hConj, ?_⟩
  intro _ _ _ _ ν _ _ _ x hAvg
  have hWitness : ∃ k₀ : H, f (conjugationHomeomorph (x * w * (k₀ : Aˣ)) y) ≠ 0 := by
    by_contra! hZero
    apply hAvg
    simp only [hZero, integral_zero]
  obtain ⟨k₀, hk₀⟩ := hWitness
  obtain ⟨c, n, hc, hRep⟩ := hFactor y hy hyReg hpy (x * w * (k₀ : Aˣ)) hk₀
  let a := idempotentScalarUnits F hp (fun i => π ^ n i)
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have : MeasurableMul H :=
    ⟨fun c => (continuous_const.mul continuous_id : Continuous (c * ·)).measurable,
      fun c => (continuous_id.mul continuous_const : Continuous (· * c)).measurable⟩
  have hAvg' : (∫ k : H, f (conjugationHomeomorph (c * a * (k : Aˣ)) y) ∂ν) ≠ 0 := by
    rw [← hRep]
    have h := integral_mul_left_eq_self (μ := ν)
      (fun k : H => f (conjugationHomeomorph (x * w * (k : Aˣ)) y)) k₀
    have hEq (k : H) : x * w * ((k₀ * k : H) : Aˣ) = x * w * (k₀ : Aˣ) * (k : Aˣ) := by
      change x * w * ((k₀ : Aˣ) * (k : Aˣ)) = _
      simp only [mul_assoc]
    simpa only [hEq] using h.trans_ne hAvg
  let η := ‖adjointEta F y‖
  let L₀ := L y
  have hη : 0 < η := norm_pos_iff.mpr hyReg
  have hL : 1 ≤ L₀ := le_max_left _ _
  have hL0 : 0 ≤ L₀ := zero_le_one.trans hL
  have hEtaL : 1 ≤ η * L₀ := (inv_le_iff_one_le_mul₀' hη).1 (le_max_right _ _)
  let S := T * L₀ ^ (2 * n₀ + 1) * W ^ 2
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hL)) (one_le_pow₀ hW)
  obtain ⟨D₀, hD₀, hD₁⟩ := exists_nat_pow_near hS hπ
  let D := D₀ + 1
  have hDlo : S ≤ q ^ D := hD₁.le
  have hDhi : q ^ D ≤ q * S := by
    rw [show D = D₀ + 1 from rfl, pow_succ', mul_comm q (q ^ D₀)]
    exact (mul_le_mul_of_nonneg_right hD₀ (zero_le_one.trans hq)).trans_eq (mul_comm _ _)
  have hCnorm : ‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖ ≤ C₀ ^ 2 * L₀ ^ (2 * n₀) := by
    calc
      _ ≤ (C₀ * L₀ ^ n₀) * (C₀ * L₀ ^ n₀) :=
        mul_le_mul ((Langlands.Archimedean.norm_val_le_unitHeight c).trans hc) ((Langlands.Archimedean.norm_inv_le_unitHeight c).trans hc)
          (norm_nonneg _) (mul_nonneg (zero_le_one.trans hC₀) (pow_nonneg hL0 _))
      _ = _ := by rw [mul_comm (2 : ℕ), pow_mul]; ring
  have hSmall : B * q ^ (-(D : ℤ)) * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖) ≤ η * r := by
    have hqD : 0 < q ^ D := pow_pos (zero_lt_one.trans_le hq) _
    have hEq : B * C₀ ^ 2 * L₀ ^ (2 * n₀) * (η * L₀) = S * (η * r) := by
      have hρ0 := hρ.ne'
      dsimp only [S, T, r]
      rw [pow_succ]
      field_simp [hρ0, hW0.ne']
      ring
    calc
      _ = (B * (‖(c : A)‖ * ‖((c⁻¹ : Aˣ) : A)‖)) / q ^ D := by
        rw [zpow_neg, zpow_natCast]
        ring
      _ ≤ _ := (div_le_iff₀ hqD).2 <| calc
        _ ≤ B * (C₀ ^ 2 * L₀ ^ (2 * n₀)) :=
          mul_le_mul_of_nonneg_left hCnorm (zero_le_one.trans hB)
        _ ≤ B * C₀ ^ 2 * L₀ ^ (2 * n₀) * (η * L₀) := by
          rw [mul_assoc B]
          exact le_mul_of_one_le_right (by positivity) hEtaL
        _ = _ := hEq
        _ ≤ _ := (mul_le_mul_of_nonneg_right hDlo (mul_nonneg hη.le hr.le)).trans_eq (mul_comm _ _)
  obtain ⟨z, hz, m, hm, ha⟩ := hCancel y hy hyReg hpy (hCusp y hy hyReg hpy) H.toSubgroup hHK ν
    r hr (fun u hu => (hHmem u).2 hu) π hπ D n c hSmall hAvg'
  let a' := idempotentScalarUnits F hp (fun i => π ^ m i)
  let u := c * a' * ((k₀ : Aˣ)⁻¹) * w⁻¹
  have hQuot : x = z * u := by
    have hcZ : c * z = z * c := Subgroup.mem_center_iff.mp hz c
    calc
      _ = (x * w * (k₀ : Aˣ)) * ((k₀ : Aˣ)⁻¹) * w⁻¹ := by simp [mul_assoc]
      _ = (c * (z * a')) * ((k₀ : Aˣ)⁻¹) * w⁻¹ := by rw [hRep, ha]
      _ = _ := by rw [← mul_assoc c z, hcZ]; simp only [u, mul_assoc]
  have hKsize : Langlands.Archimedean.unitHeight (k₀ : Aˣ) ≤ R₀ := by
    have hSmallK (k : H) : ‖(k : Aˣ).val‖ ≤ ‖(1 : A)‖ + 1 := by
      have h := (norm_add_le (1 : A) ((k : Aˣ).val - 1)).trans <|
        add_le_add_right (((hHmem k).1 k.property).trans (hrρ.trans hρ₁)) _
      have hEq : (1 : A) + ((k : Aˣ).val - 1) = (k : Aˣ).val := by abel
      rwa [hEq] at h
    rw [Langlands.Archimedean.unitHeight, max_le_iff, max_le_iff]
    exact ⟨hR₀, (hSmallK k₀).trans (le_max_right _ _),
      (hSmallK k₀⁻¹).trans (le_max_right _ _)⟩
  have hA' : Langlands.Archimedean.unitHeight a' ≤ P * (q * S) ^ d := by
    have h := hPowerSize π hq m (d * D) hm
    rw [Nat.mul_comm d D, pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg (zero_le_one.trans hq) _) hDhi _) (zero_le_one.trans hP))
  have hSize : Langlands.Archimedean.unitHeight u ≤ C * L₀ ^ N * W ^ M := by
    have hU : Langlands.Archimedean.unitHeight u ≤ Langlands.Archimedean.unitHeight c * Langlands.Archimedean.unitHeight a' * Langlands.Archimedean.unitHeight (k₀ : Aˣ) * W := by
      have h₀ (u : Aˣ) : 0 ≤ Langlands.Archimedean.unitHeight u := zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight u)
      dsimp only [u]
      refine (Langlands.Archimedean.unitHeight_mul_le _ _).trans ?_
      rw [Langlands.Archimedean.unitHeight_inv, ← show W = Langlands.Archimedean.unitHeight w from rfl]
      apply mul_le_mul_of_nonneg_right _ hW0.le
      refine (Langlands.Archimedean.unitHeight_mul_le _ _).trans ?_
      rw [Langlands.Archimedean.unitHeight_inv]
      exact mul_le_mul_of_nonneg_right (Langlands.Archimedean.unitHeight_mul_le _ _) (h₀ _)
    calc
      _ ≤ _ := hU
      _ ≤ C₀ * L₀ ^ n₀ * (P * (q * S) ^ d) * R₀ * W := by
        have h₀ (u : Aˣ) : 0 ≤ Langlands.Archimedean.unitHeight u := zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight u)
        apply mul_le_mul_of_nonneg_right _ hW0.le
        exact mul_le_mul (mul_le_mul hc hA' (h₀ _) (by positivity)) hKsize (h₀ _) (by positivity)
      _ = _ := by
        dsimp only [S, C, N, M]
        rw [show q * (T * L₀ ^ (2 * n₀ + 1) * W ^ 2) = (q * T) * L₀ ^ (2 * n₀ + 1) * W ^ 2 by ring]
        simp only [mul_pow, pow_mul, pow_add, pow_one]
        ring
  refine ⟨u, ((unitSize_le_iff u).1 hSize).2, ?_⟩
  rw [hQuot, QuotientGroup.mk_mul (Subgroup.center Aˣ) z u, (QuotientGroup.eq_one_iff z).2 hz, one_mul]

theorem cartanAverageSupport : CartanAverageSupportStatement F hp := by
  intro π hπ Y hY f C₀ n₀ hC₀ hFactor hCusp
  obtain ⟨K, hK, _, hSmall, hSupport⟩ :=
    cartanAverageSupportIn F hp univ isOpen_univ (mem_univ _) π hπ Y hY f C₀ n₀ hC₀ hFactor hCusp
  exact ⟨K, hK, hSmall, hSupport⟩

end Langlands.HarmonicAnalysis.UnitConjugation

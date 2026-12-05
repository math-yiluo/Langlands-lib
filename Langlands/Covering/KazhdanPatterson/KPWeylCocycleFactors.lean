import Langlands.Covering.KazhdanPatterson.KPCentralLiftIntertwiners
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion

/-! # Normalizing factors of products of Weyl elements and generic parameters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions permutationInversionCount permutationOnPairs
  prod_permutationInversions_mul_of_length_additive)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurent_eq_zero_of_eval_on_open)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Generic parameters -/

section Generic

variable {r : ℕ}

/-- The nonvanishing set of a finite Laurent function which does not vanish identically is open
    and dense. -/
theorem IsFiniteLaurentFunction.isOpen_dense_ne_zero {φ : (Fin r → ℂˣ) → ℂ}
    (hφ : IsFiniteLaurentFunction φ) (hne : ∃ z, φ z ≠ 0) :
    IsOpen {z | φ z ≠ 0} ∧ Dense {z | φ z ≠ 0} := by
  obtain ⟨p, hp⟩ := hφ
  have he : {z | φ z ≠ 0} = {z | finiteLaurentEvaluation z p ≠ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, hp z]
  rw [he]
  refine ⟨isOpen_ne_fun (continuous_finiteLaurentEvaluation p) continuous_const, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  obtain ⟨z₀, hz₀⟩ := hne
  apply hz₀
  rw [hp z₀, finiteLaurent_eq_zero_of_eval_on_open p hU hUne (fun z hz => by
    by_contra hz'
    exact (Set.eq_empty_iff_forall_notMem.mp h) z ⟨hz, hz'⟩), map_zero]

/-- Parameters making finitely many root monomials, with given coefficients, small. This is the
    argument of `kpUnramifiedConvergenceChamber_nonempty`. -/
private theorem exists_small_root_ratios {n : ℕ} (hn₀ : n ≠ 0)
    (S : Finset (Fin r × Fin r)) (hS : ∀ ij ∈ S, ij.1 < ij.2)
    (v : Fin r → Fin r → ℂˣ) :
    ∃ z : Fin r → ℂˣ, ∀ ij ∈ S,
      ‖((v ij.1 ij.2 * (z ij.1 ^ n / z ij.2 ^ n) : ℂˣ) : ℂ)‖ < 1 := by
  let b := 1 + ∑ ij ∈ S, ‖(v ij.1 ij.2 : ℂ)‖
  have hb : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let t : ℝ := (2 * b)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) hb₀)
  have ht₁ : t ≤ 1 := (inv_le_one₀ (mul_pos (by norm_num) hb₀)).mpr (by linarith)
  let a : ℂˣ := Units.mk0 (t : ℂ) (by exact_mod_cast ht.ne')
  let z (i : Fin r) := a ^ (-(i.val : ℤ))
  refine ⟨z, ?_⟩
  intro ij hij
  have hlt : ij.1 < ij.2 := hS ij hij
  let e : ℤ := ((ij.2.val : ℤ) - ij.1.val) * n
  have he : 1 ≤ e := by
    change 1 ≤ ((ij.2.val : ℤ) - ij.1.val) * (n : ℤ)
    have he₁ : (1 : ℤ) ≤ ij.2.val - (ij.1.val : ℤ) := by omega
    have he₂ : (1 : ℤ) ≤ n := by omega
    simpa only [one_mul] using mul_le_mul he₁ he₂ (by decide : (0 : ℤ) ≤ 1) (by omega)
  have hmonomial : z ij.1 ^ n / z ij.2 ^ n = a ^ e := by
    dsimp [z, e]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, div_eq_mul_inv, ← zpow_sub]
    congr 1
    ring
  have ha : ‖(a : ℂ)‖ = t := by simp [a, abs_of_pos ht]
  have hsmall : ‖((a ^ e : ℂˣ) : ℂ)‖ ≤ t := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ha]
    simpa only [zpow_one] using zpow_le_zpow_right_of_le_one₀ ht ht₁ he
  have hχ : ‖(v ij.1 ij.2 : ℂ)‖ ≤ b :=
    (Finset.single_le_sum (f := fun ij => ‖(v ij.1 ij.2 : ℂ)‖)
      (fun _ _ => norm_nonneg _) hij).trans (by dsimp [b]; linarith)
  rw [hmonomial, Units.val_mul, norm_mul]
  calc
    ‖(v ij.1 ij.2 : ℂ)‖ * ‖((a ^ e : ℂˣ) : ℂ)‖ ≤ b * t :=
      mul_le_mul hχ hsmall (norm_nonneg _) hb₀.le
    _ = 1 / 2 := by
      dsimp [t]
      field_simp [hb₀.ne']
    _ < 1 := by norm_num

end Generic

/-! ### Products over inverted roots -/

section Products

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The regularizing factor of a length-additive product is the factor of the right element
    times the factor of the left element at the root characters transported by the right one. -/
theorem kpIntertwiningRegularizingFactor_mul_of_length_add {r : ℕ} (π : Fˣ)
    {w₁ w₂ : Equiv.Perm (Fin r)}
    (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (χ χ' : Fin r → Fin r → Fˣ →* ℂˣ) (hχ : ∀ i j, χ' i j = χ (w₂.symm i) (w₂.symm j)) :
    kpIntertwiningRegularizingFactor π (w₁ * w₂) χ =
      kpIntertwiningRegularizingFactor π w₂ χ * kpIntertwiningRegularizingFactor π w₁ χ' := by
  unfold kpIntertwiningRegularizingFactor
  rw [prod_permutationInversions_mul_of_length_additive w₁ w₂ hlen]
  congr 1
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [hχ]
  rfl

end Products

section Factors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The normalizing denominator at an unramified twist is the evaluation of one Laurent
    polynomial in the parameters. -/
theorem kpIntertwiningNormalizingDenominator_eq_eval (X : KPPrincipalSeriesCharacter σ D ε)
    (w : Equiv.Perm (Fin (s + 1))) (z : Fin (s + 1) → ℂˣ) :
    kpIntertwiningNormalizingDenominator ϖ w (kpUnramifiedRootCharacters hϖ X H c hA hσ z) =
      finiteLaurentEvaluation z (kpRegularizingPolynomial n ϖ w (fun i j =>
        kpAbsoluteValueCharacter F * kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i j)) := by
  rw [kpRegularizingPolynomial_eval hϖ]
  unfold kpIntertwiningNormalizingDenominator kpUnramifiedRootCharacters
  congr 1
  funext i j
  rw [kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.mul_apply, mul_assoc]

theorem isFiniteLaurentFunction_kpIntertwiningNormalizingDenominator
    (X : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin (s + 1))) :
    IsFiniteLaurentFunction (fun z =>
      kpIntertwiningNormalizingDenominator ϖ w (kpUnramifiedRootCharacters hϖ X H c hA hσ z)) :=
  ⟨_, kpIntertwiningNormalizingDenominator_eq_eval hϖ H c hA hσ X w⟩

/-- The normalizing denominator at an unramified twist does not vanish identically: it is
    nonzero where all the twisted root values are small. -/
theorem exists_kpIntertwiningNormalizingDenominator_ne_zero (hn₀ : n ≠ 0)
    (X : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin (s + 1))) :
    ∃ z, kpIntertwiningNormalizingDenominator ϖ w
      (kpUnramifiedRootCharacters hϖ X H c hA hσ z) ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_small_root_ratios hn₀ (permutationInversions (s + 1) w)
    (fun ij hij => ((GeneralLinear.mem_permutationInversions_iff _ _ _).mp hij).1)
    (fun i j => (kpAbsoluteValueCharacter F *
      kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i j) ϖ)
  refine ⟨z, ?_⟩
  unfold kpIntertwiningNormalizingDenominator kpIntertwiningRegularizingFactor
  rw [Finset.prod_ne_zero_iff]
  intro ij hij
  apply kpInverseTateFactor_ne_zero_of_norm_lt_one
  unfold kpUnramifiedRootCharacters
  beta_reduce
  rw [kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ]
  simp only [MonoidHom.mul_apply, Conductor.UnramifiedPrincipalSeries.character_uniformizer] at hz ⊢
  rw [← mul_assoc]
  exact hz ij hij

/-- The normalizing denominator of a length-additive product at `z` is the denominator of the
    right element at `z` times that of the left element for the Weyl pullback at
    `i ↦ z (w₂⁻¹ i)`. -/
theorem kpIntertwiningNormalizingDenominator_mul_of_length_add
    (X : KPPrincipalSeriesCharacter σ D ε) {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    {g₂ : σ.Extension} (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (z : Fin (s + 1) → ℂˣ) :
    kpIntertwiningNormalizingDenominator ϖ (w₁ * w₂) (kpUnramifiedRootCharacters hϖ X H c hA hσ z) =
      kpIntertwiningNormalizingDenominator ϖ w₂ (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
        kpIntertwiningNormalizingDenominator ϖ w₁
          (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ (fun i => z (w₂.symm i))) := by
  unfold kpIntertwiningNormalizingDenominator
  exact kpIntertwiningRegularizingFactor_mul_of_length_add ϖ hlen _ _ (fun i j => by
    rw [kpUnramifiedRootCharacters_weylTwist_apply hϖ X H c hA hσ h₂])

/-- The normalization scale of a length-additive product is the scale of the right element times
    that of the left element for the Weyl pullback. -/
theorem kpIntertwiningNormalizationScale_mul_of_length_add
    (X : KPPrincipalSeriesCharacter σ D ε) (m : ℝ) {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    {g₂ : σ.Extension} (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂) :
    kpIntertwiningNormalizationScale hn X H c hA hσ m (w₁ * w₂) =
      kpIntertwiningNormalizationScale hn X H c hA hσ m w₂ *
        kpIntertwiningNormalizationScale hn (X.weylTwist h₂) H c hA hσ m w₁ := by
  unfold kpIntertwiningNormalizationScale
  rw [prod_permutationInversions_mul_of_length_additive w₁ w₂ hlen]
  congr 1
  refine Finset.prod_congr rfl fun ij _ => ?_
  dsimp only
  congr 2
  rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist, kpRootPowerCharacter_weylTwist]
  rfl

/-- The identity permutation has normalizing denominator `1`. -/
theorem kpIntertwiningNormalizingDenominator_one (χ : Fin (s + 1) → Fin (s + 1) → Fˣ →* ℂˣ) :
    kpIntertwiningNormalizingDenominator ϖ (1 : Equiv.Perm (Fin (s + 1))) χ = 1 := by
  rw [kpIntertwiningNormalizingDenominator, kpIntertwiningRegularizingFactor,
    permutationInversions_one_eq_empty, Finset.prod_empty]

/-- The identity permutation has normalization scale `1`. -/
theorem kpIntertwiningNormalizationScale_one (X : KPPrincipalSeriesCharacter σ D ε) (m : ℝ) :
    kpIntertwiningNormalizationScale hn X H c hA hσ m (1 : Equiv.Perm (Fin (s + 1))) = 1 := by
  rw [kpIntertwiningNormalizationScale, permutationInversions_one_eq_empty, Finset.prod_empty]

end Factors

end Langlands.KazhdanPatterson

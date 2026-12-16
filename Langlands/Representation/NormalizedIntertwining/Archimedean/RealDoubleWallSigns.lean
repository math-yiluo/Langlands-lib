import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDoubleWallLanding

/-! # A Jacquet functional with prescribed exponents and lower-root equation -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped TensorProduct Matrix.Norms.Operator
namespace Langlands.NormalizedIntertwining.Archimedean.Wall
open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealJacquetFrobenius RealBlockJacquet RealBlockMultiplier RealBlockRotation
  RealBlockFourierFinite RealBlockDerivative RealCharacterCrossing RealBlockFlatJacquet
  RealInterlacedJacquet RealBlockPosition GramFormula
attribute [local instance 100] LieRing.ofAssociativeRing
open InductionStages

/-- Fixed normalized exponents and an annihilating power of the indicated lower root. -/
def RootFunctional {n r : ℕ} (ds : List RealBlock) (τ : Fin n → ℂ) (hr : r + 1 < n)
    (k : ℕ) : Prop :=
  ∃ (ℓ : KF n ds →ₗ[ℂ] ℂ) (a : Fin n → ℂ) (e : Fin n → Fin 2),
    ℓ ≠ 0 ∧ IsRealJacquetFunctional n (realStandardRep n ds) (realStandardLie n ds) ℓ a e ∧
    expo a = τ ∧ ∀ v : KF n ds,
      ℓ ((realStandardLie n ds (1 ⊗ₜ[ℝ] Matrix.single (ib hr) (ia hr) (1 : ℝ)) ^ k) v) = 0

variable {n : ℕ} {ds : List RealBlock}

-- Keep the position, exponent vector and power in the binomial construction
-- of RealBlockFlatJacquet.exists_of_comp.
private theorem root_of_comp {τ : Fin n → ℂ} {e : Fin n → Fin 2} (B : KF n ds →ₗ[ℂ] KF n (PL τ e))
    (hrep : ∀ κ v, B (realStandardRep n ds κ v) = realStandardRep n (PL τ e) κ (B v))
    (hlie : ∀ Y v, B (realStandardLie n ds Y v) = realStandardLie n (PL τ e) Y (B v))
    {r : ℕ} (hr : r + 1 < n) {k : ℕ} (hk : 0 < k) (hτ : τ (ia hr) - τ (ib hr) = k)
    (hodd : Odd (k + (e (ia hr)).val + (e (ib hr)).val))
    (v : KF n ds) (hv : blockFourierCoefficient n r (par hr e) (B v) 1 ≠ 0) :
    RootFunctional ds (τ ∘ sw hr) hr k := by
  set ε : ℤ := ((par hr e : ℕ) : ℤ) with hεdef
  have hε : ε = 0 ∨ ε = 1 := par_cases hr e
  have hpar : Even ((k : ℤ) - 1 - ε) := by
    rw [hεdef, Int.even_iff]
    unfold par
    obtain ⟨m, hm⟩ := hodd
    omega
  set μ := binomialMultiplier k ε with hμdef
  have hrec : IsRecurrent (τ (ia hr) - τ (ib hr) + 1) (par hr e) μ := by
    rw [hτ]
    exact isRecurrent_binomialMultiplier hk hε hpar
  have hsym : IsSymmetric (par hr e) ((-1) ^ par hr e) μ :=
    isSymmetric_binomialMultiplier k hε
  have hJ := isJacquet_cross hr τ e hrec hsym
  have hsign : ∀ (i : Fin n) (w : KF n (PL τ e)),
      blockJacquet n (PL τ e) r μ (realStandardRep n (PL τ e) (signReflection n i) w) =
        (-1) ^ ((e ∘ sw hr) i).val * blockJacquet n (PL τ e) r μ w := fun i w => (hJ.2 i w).2
  have ha : crossExp hr τ (ia hr) - crossExp hr τ (ib hr) = 1 - (k : ℂ) := by
    rw [crossExp_sub]
    linear_combination -hτ
  have hwin : ∀ (j : ℤ) (f : KF n (PL τ e)), μ j * blockFourierCoefficient n r j f 1 ≠ 0 →
      |j| < k ∧ Even ((k : ℤ) - 1 - j) := by
    intro j f h
    have hj : Even (j - ε) := by
      by_contra hj
      exact h (by rw [blockFourierCoefficient_eq_zero_of_not_even hr (PL_parity hr τ e) f hj 1,
        mul_zero])
    refine ⟨(binomialMultiplier_ne_zero_iff hk hε hpar hj).mp (left_ne_zero_of_mul h), ?_⟩
    rw [Int.even_iff] at hj hpar ⊢
    omega
  have hpow := blockJacquet_pow_eq_zero hr hJ hk ha hwin
  have hμ0 : μ ε ≠ 0 := by
    refine (binomialMultiplier_ne_zero_iff (k := ε) hk hε hpar
      (by rw [sub_self]; exact Even.zero)).mpr ?_
    rw [Int.even_iff] at hpar
    rw [abs_lt]
    omega
  refine ⟨blockJacquet n (PL τ e) r μ ∘ₗ B, crossExp hr τ, e ∘ sw hr,
    blockJacquet_comp_ne_zero hr hsign B hrep hμ0 v hv,
    ⟨fun X hX w => ?_, fun j w => ⟨?_, ?_⟩⟩, expo_crossExp hr τ, fun w => ?_⟩
  · simp only [LinearMap.comp_apply, hlie]
    exact hJ.1 X hX (B w)
  · simp only [LinearMap.comp_apply, hlie]
    exact (hJ.2 j (B w)).1
  · simp only [LinearMap.comp_apply, hrep]
    exact (hJ.2 j (B w)).2
  · rw [LinearMap.comp_apply, map_pow_lie B hlie]
    exact hpow (B w)

/-- Vanishing of the small modes at `b` permits the sign change there.
A nonzero test coefficient then gives the root equation at `r`. -/
def RealDoubleWallSigns : Prop :=
  ∀ {n : ℕ} {ds : List RealBlock} {τ : Fin n → ℂ} {e : Fin n → Fin 2}
    (B : KF n ds →ₗ[ℂ] KF n (PL τ e))
    (_hrep : ∀ κ v, B (realStandardRep n ds κ v) = realStandardRep n (PL τ e) κ (B v))
    (_hlie : ∀ Y v, B (realStandardLie n ds Y v) = realStandardLie n (PL τ e) Y (B v))
    {b : ℕ} (hb : b + 1 < n) {k₁ : ℕ} (_hτ₁ : τ (ia hb) - τ (ib hb) = k₁)
    (_hodd₁ : Odd (k₁ + (e (ia hb)).val + (e (ib hb)).val))
    {e' : Fin n → Fin 2}
    (_he_off : ∀ i : Fin n, i ≠ ia hb → i ≠ ib hb → e' i = e i)
    (_he_p : (-1 : ℂ) ^ (e' (ia hb)).val = -(-1) ^ (e (ia hb)).val)
    (_he_q : (-1 : ℂ) ^ (e' (ib hb)).val = -(-1) ^ (e (ib hb)).val)
    {r : ℕ} (hr : r + 1 < n) {k₂ : ℕ} (_hk₂ : 0 < k₂) (_hτ₂ : τ (ia hr) - τ (ib hr) = k₂)
    (_hodd₂ : Odd (k₂ + (e' (ia hr)).val + (e' (ib hr)).val))
    (_hwin : ∀ (v : KF n ds) (j : ℤ), |j| < k₁ → ∀ κ ∈ unitaryCompact ℝ n,
        blockFourierCoefficient n b j (B v) κ = 0)
    (_hmain : ∃ v : KF n ds, coeff ((par hr e' : ℕ) : ℤ) (fun θ => ∑ᶠ j : ℤ, ((Int.sign j : ℤ) : ℂ) *
        blockFourierCoefficient n b j (B v) (blockRotation n r θ)) ≠ 0),
    RootFunctional ds (τ ∘ sw hr) hr k₂

#check RealDoubleWallSigns

theorem realDoubleWallSigns : RealDoubleWallSigns := by
  intro n ds τ e B hrep hlie b hb k₁ hτ₁ hodd₁ e' he_off he_p he_q r hr k₂ hk₂ hτ₂ hodd₂ hwin hmain
  obtain ⟨v, hv⟩ := hmain
  set ε : ℤ := ((par hb e : ℕ) : ℤ) with hεdef
  have hδ : (τ (ia hb) + ((n : ℂ) - 1) / 2 - (((ia hb : Fin n) : ℕ) : ℂ)) -
      (τ (ib hb) + ((n : ℂ) - 1) / 2 - (((ib hb : Fin n) : ℕ) : ℂ)) = (k₁ : ℂ) + 1 := by
    have h := hτ₁
    simp only [ia, ib] at h ⊢
    push_cast
    linear_combination h
  have hεw : Even (ε - k₁ - 1) := by
    rw [hεdef, Int.even_iff]
    unfold par
    obtain ⟨m, hm⟩ := hodd₁
    omega
  have hflat : ∀ (w : KF n ds) (j : ℤ), blockFourierCoefficient n b j (B w) 1 ≠ 0 →
      (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) (j + 2) * (((k₁ : ℂ) + 1) + j) =
          (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) j * (((k₁ : ℂ) + 1) + j) ∧
        (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) (j - 2) * (((k₁ : ℂ) + 1) - j) =
          (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) j * (((k₁ : ℂ) + 1) - j) :=
    fun w j hj => flat_sign_of hεw (c := fun j => blockFourierCoefficient n b j (B w) 1)
      (fun j hj => hwin w j hj 1 (one_mem _))
      (fun j hj => blockFourierCoefficient_eq_zero_of_not_even hb (PL_parity hb τ e) (B w) hj 1)
      rfl j hj
  have hψ := isRealJacquetFunctional_comp_flat hb (PL_position_exp τ e) (PL_parity hb τ e) hδ
    B hrep hlie hflat (isSymmetric_sign _) (e := e')
    (fun i h1 h2 => by rw [he_off i h1 h2, PL_position_neg_one])
    (by
      rw [he_p, show realPositionCharacter (PL τ e) b (-1) = (-1) ^ (e (ia hb)).val from
        PL_position_neg_one τ e (ia hb)]
      ring)
    (by
      rw [he_q, show realPositionCharacter (PL τ e) (b + 1) (-1) = (-1) ^ (e (ib hb)).val from
        PL_position_neg_one τ e (ib hb)]
      ring)
  have hsign : ∀ (i : Fin n) (w : KF n ds),
      (blockJacquet n (PL τ e) b (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) ∘ₗ B)
          (realStandardRep n ds (signReflection n i) w) =
        (-1) ^ (e' i).val *
          (blockJacquet n (PL τ e) b (fun j : ℤ => ((Int.sign j : ℤ) : ℂ)) ∘ₗ B) w :=
    fun i w => (hψ.2 i w).2
  have ht : expo (fun i : Fin n => τ i + ((n : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)) = τ := by
    funext i
    unfold expo
    ring
  rw [← ht]
  refine root_of_comp (frobMap hψ) (frobMap_rep hψ) (frobMap_lie hψ) hr hk₂ ?_ hodd₂ v ?_
  · rwa [ht]
  · rw [blockFourierCoefficient_eq_coeff]
    have h : (fun θ : ℝ => ((frobMap hψ v : KF n _) : Langlands.GeneralLinear n ℝ → ℂ)
        (blockRotation n r θ * 1)) = (2 * (Real.pi : ℂ))⁻¹ • fun θ => ∑ᶠ j : ℤ,
          ((Int.sign j : ℤ) : ℂ) * blockFourierCoefficient n b j (B v) (blockRotation n r θ) := by
      funext θ
      rw [frobMap_coe, mul_one,
        frobFun_comp_apply_of_mem B hrep hsign v (blockRotation_mem_unitaryCompact n r θ)]
      rfl
    rw [h, coeff_smul]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hv

end Langlands.NormalizedIntertwining.Archimedean.Wall

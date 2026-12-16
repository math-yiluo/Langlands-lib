import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDoubleWallSigns

/-! # A lower-root equation on two adjacent equal-weight discrete blocks -/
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

/-- Both pairs of endpoints are ordered with the smaller real part first. -/
def adjacentExponents (d e : ComplexCharacterData) (q : ℕ) : Fin 4 → ℂ :=
  ![e.exponent + q/2, d.exponent + q/2, e.exponent - q/2, d.exponent - q/2]

-- Specialize the mirrored interlacing calculation to equal weights and gap one.
-- The transported window permits the final sign change unconditionally.
private theorem adjacent_test {d e : ComplexCharacterData} {q k r m : ℕ}
    (hpd : d.weight.natAbs = q) (hqe : e.weight.natAbs = q) (hq : 0 < q)
    (hk : k = 1) (hr : r = 0) (hrm : r + m = q + 1) (hde : d.exponent - e.exponent = 1)
    {μ0 : ℤ → ℂ} {a0 : Fin 4 → ℂ} {e0 : Fin 4 → Fin 2}
    (hψ0 : RotationData (pair d e) 0 μ0 a0 e0)
    (hx0 : expo a0 0 = d.exponent + q/2) (hx1' : expo a0 1 = d.exponent - q/2)
    (hx2 : expo a0 2 = e.exponent + q/2) (hx3 : expo a0 3 = e.exponent - q/2)
    (he0 : (e0 0).val = (q + 1 + k % 2) % 2) (he1 : (e0 1).val = k % 2)
    (he2 : (e0 2).val = (q + 1) % 2) (he3 : (e0 3).val = 0)
    (hμ0p : μ0 (m : ℤ) = 1) (hμ0m : μ0 (-(m : ℤ)) = (-1) ^ (k % 2))
    {μ1 : ℤ → ℂ} (hrec1 : IsRecurrent (1 - ((q - k : ℕ) : ℂ)) (((q + 1 + k) % 2 : ℕ) : ℤ) μ1)
    (hsym1 : IsSymmetric (((q + 1 + k) % 2 : ℕ) : ℤ) ((-1) ^ ((q + 1 + k) % 2)) μ1)
    (hμ1 : μ1 (-((m - k % 2 : ℕ) : ℤ)) ≠ 0) :
    RootFunctional (pair d e) (adjacentExponents d e q) h40 k := by
  have hC : expo a0 1 - expo a0 3 = (k : ℂ) := by
    rw [hx1', hx3, hk, Nat.cast_one]
    linear_combination hde
  have hB : expo a0 1 - expo a0 2 = -((q - k : ℕ) : ℂ) := by
    rw [hx1', hx2, Nat.cast_sub (by omega : k ≤ q), hk, Nat.cast_one]
    linear_combination hde
  have hQ : expo a0 2 - expo a0 3 = (q : ℂ) := by rw [hx2, hx3]; ring
  have hA : expo a0 0 - expo a0 2 = (k : ℂ) := by
    rw [hx0, hx2, hk, Nat.cast_one]
    linear_combination hde
  have hsgn : (-1 : ℂ) ^ (k % 2) * (-Complex.I) ^ r =
      (-1) ^ (k % 2) * Complex.I ^ r := sign_I_pow (by omega)
  -- the arithmetic facts of the main evaluation (stated early: `omega` is slow in the later context)
  have ar_rm : 0 < r + m := by omega
  have ar_km : k % 2 ≤ m := by omega
  have ar_j : ∀ j : ℤ, |j| + 1 < ((r + m : ℕ) : ℤ) → |j| < (q : ℤ) := fun j hj => by omega
  have ar_s : k % 2 ≤ 1 := by omega
  have ar_m : 0 < m := by omega
  have ar_par : Even (((r + m : ℕ) : ℤ) - (((q + 1) % 2 : ℕ) : ℤ)) := by
    rw [Int.even_iff]
    omega
  -- the tail step at the middle block
  have hpar1 : par h41 e0 = (q + 1 + k) % 2 := by
    unfold par
    rw [ia41, ib41, he1, he2]
    omega
  have hδ1 : expo a0 (ia h41) - expo a0 (ib h41) + 1 = 1 - ((q - k : ℕ) : ℂ) := by
    rw [ia41, ib41, hB]
    ring
  have hJ1 := isJacquet_cross h41 (expo a0) e0 (μ := μ1) (by rw [hδ1, hpar1]; exact hrec1)
    (by rw [hpar1]; exact hsym1)
  -- the generic step at the block `2`
  have hx1 : ∀ i, expo (crossExp h41 (expo a0)) i = expo a0 (sw h41 i) := fun i => by
    rw [expo_crossExp]
    rfl
  have hpar2 : par h42 (e0 ∘ sw h41) = k % 2 := by
    unfold par
    simp only [Function.comp_apply]
    rw [ia42, ib42, sw41_2, sw41_3, he1, he3]
    omega
  set ε2 : ℤ := ((par h42 (e0 ∘ sw h41) : ℕ) : ℤ) with hε2def
  have hε2 : ε2 = 0 ∨ ε2 = 1 := par_cases h42 _
  have hν : 0 < (((k : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 0 < k)
  have hδ2 : expo (crossExp h41 (expo a0)) (ia h42) - expo (crossExp h41 (expo a0)) (ib h42) + 1 =
      ((k : ℕ) : ℂ) + 1 := by
    rw [hx1, hx1, ia42, ib42, sw41_2, sw41_3, hC]
  have hsym2 : IsSymmetric (par h42 (e0 ∘ sw h41)) ((-1) ^ par h42 (e0 ∘ sw h41))
      (genericMultiplier ((k : ℕ) : ℂ) ε2) :=
    isSymmetric_genericMultiplier ((k : ℕ) : ℂ) hε2
  have hJ2 := isJacquet_cross h42 (expo (crossExp h41 (expo a0))) (e0 ∘ sw h41)
    (by rw [hδ2]; exact isRecurrent_genericMultiplier hν hε2) hsym2
  have hμ2 : ∀ j, genericMultiplier ((k : ℕ) : ℂ) ε2 j ≠ 0 := by
    refine genericMultiplier_ne_zero hν hε2 fun m' h => ?_
    have h' : ((k : ℕ) : ℤ) = ε2 + 2 * m' + 1 := by exact_mod_cast h
    rw [hε2def, hpar2] at h'
    omega
  -- the exponents and signs after the two steps
  have hT : ∀ i, expo (crossExp h42 (expo (crossExp h41 (expo a0)))) i =
      expo a0 (sw h41 (sw h42 i)) := fun i => by
    rw [expo_crossExp, expo_crossExp]
    rfl
  have hE0 : ((e0 ∘ sw h41) ∘ sw h42) 0 = e0 0 := by
    simp only [Function.comp_apply, sw42_0, sw41_0]
  have hE1 : ((e0 ∘ sw h41) ∘ sw h42) 1 = e0 2 := by
    simp only [Function.comp_apply, sw42_1, sw41_1]
  have hE2 : ((e0 ∘ sw h41) ∘ sw h42) 2 = e0 3 := by
    simp only [Function.comp_apply, sw42_2, sw41_3]
  have hE3 : ((e0 ∘ sw h41) ∘ sw h42) 3 = e0 1 := by
    simp only [Function.comp_apply, sw42_3, sw41_2]
  -- the flipped signs of the final functional
  obtain ⟨e', he'0, he'1, he'2, he'3⟩ : ∃ e' : Fin 4 → Fin 2, e' 0 = e0 0 ∧
      (e' 1).val = q % 2 ∧ (e' 2).val = 1 ∧ e' 3 = e0 1 :=
    ⟨![e0 0, ⟨q % 2, Nat.mod_lt _ two_pos⟩, 1, e0 1], rfl, rfl, rfl, rfl⟩
  have hpar3 : par h40 e' = (1 + k % 2) % 2 := by
    unfold par
    rw [ia40, ib40, he'0, he0, he'1]
    omega
  have hwin := realDoubleWallLanding hψ0 hJ1 hJ2 (by rwa [hqe]) (by rwa [hqe])
    (by omega) (by rwa [hqe]) he3
    (by rw [hqe, show q + 2 = q + 1 + k by omega]
        rw [show 2 - (q : ℂ) = 1 - ((q - k : ℕ) : ℂ) by
          rw [Nat.cast_sub (by omega : k ≤ q), hk, Nat.cast_one]; ring]
        exact hrec1)
    (by rw [hqe, show q + 2 = q + 1 + k by omega]; exact hsym1)
    (by
      have hrec2 := isRecurrent_genericMultiplier hν hε2
      rw [show (k : ℂ) + 1 = 2 by rw [hk, Nat.cast_one]; norm_num,
          show ε2 = 1 by rw [hε2def, hpar2]; omega] at hrec2
      rw [show ε2 = 1 by rw [hε2def, hpar2]; omega]
      exact hrec2)
    (by rw [hpar2, show k % 2 = 1 by omega, pow_one, Nat.cast_one] at hsym2; exact hsym2)
  rw [hqe] at hwin
  have hfin : (expo (crossExp h42 (expo (crossExp h41 (expo a0)))) ∘ sw h40) =
      adjacentExponents d e q := by
    funext i
    rw [Function.comp_apply,hT]
    fin_cases i
    · exact hx2
    · exact hx0
    · exact hx3
    · exact hx1'
  rw [← hfin]
  refine realDoubleWallSigns ((frobMap hJ2).comp ((frobMap hJ1).comp (frobMap hψ0)))
    (fun κ v => ?_) (fun Y v => ?_) h41 (k₁ := q) ?_ ?_ (e' := e') ?_ ?_ ?_ h40
    (k₂ := k) (by omega) ?_ ?_ hwin ?_
  · simp only [LinearMap.comp_apply, frobMap_rep]
  · simp only [LinearMap.comp_apply, frobMap_lie]
  · rw [hT, hT, ia41, ib41, sw42_1, sw41_1, sw42_2, sw41_3, hQ]
  · rw [ia41, ib41, hE1, hE2, he2, he3, Nat.odd_iff]
    omega
  · intro i h1 h2
    fin_cases i
    · show e' 0 = ((e0 ∘ sw h41) ∘ sw h42) 0
      rw [he'0, hE0]
    · exact absurd rfl h1
    · exact absurd rfl h2
    · show e' 3 = ((e0 ∘ sw h41) ∘ sw h42) 3
      rw [he'3, hE3]
  · rw [ia41, he'1, hE1, he2]
    exact neg_one_pow_mod_flip q
  · rw [ib41, he'2, hE2, he3]
    norm_num
  · rw [hT, hT, ia40, ib40, sw42_0, sw41_0, sw42_1, sw41_1, hA]
  · rw [ia40, ib40, he'0, he0, he'1]
    rw [Nat.odd_iff]
    omega
  -- Use the same compact test as the mirrored interlacing argument.
  have hQ0 : (-1 : ℂ) ^ (![m, 0, r + m, 0] : Fin 4 → ℕ) 0 = (-1) ^ (d.weight.natAbs + 1) := by
    show (-1 : ℂ) ^ m = _
    rw [hpd]
    exact neg_one_pow_congr (by omega)
  have hQ2 : (-1 : ℂ) ^ (![m, 0, r + m, 0] : Fin 4 → ℕ) 2 = (-1) ^ (e.weight.natAbs + 1) := by
    show (-1 : ℂ) ^ (r + m) = _
    rw [hrm, hqe]
  obtain ⟨v, hv⟩ := exists_test_of (d := d) (e := e) (Fp_mem_PF h42 vA vB r m)
    (isSignEq_Fp2 vA vB r m) hQ0 (by simp) hQ2 (by simp) (Fp2_rot0 vA vB r m)
    (by rw [hpd, abs_of_nonneg (Int.natCast_nonneg _)]; omega) (Fp2_rot2 vA vB r m)
    (by rw [hqe, abs_of_nonneg (Int.natCast_nonneg _)]; omega)
  refine ⟨v, ?_⟩
  -- the first step on `SO(4)`
  have hH1 : Gp h42 vA vB r m + (-1 : ℂ) ^ (k % 2) • Gm h42 vA vB r m ∈
      Sm vA vB r m :=
    Submodule.add_mem _ (Gp_mem_Sm h42 vA vB r m)
      (Submodule.smul_mem _ _ (Gm_mem_Sm h42 vA vB r m))
  have hw0 : ∀ κ ∈ SOset 4, ((frobMap hψ0 v : KF 4 _) : Langlands.GeneralLinear 4 ℝ → ℂ) κ =
      (Gp h42 vA vB r m + (-1 : ℂ) ^ (k % 2) • Gm h42 vA vB r m)
        (κ : Matrix (Fin 4) (Fin 4) ℝ) := by
    intro κ hκ
    rw [frobMap_eq_two_mode hψ0 v (N := (m : ℤ)) (by omega)
      (test_two_mode hv (Fp2_rot0 vA vB r m)) hκ, hμ0p, hμ0m]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpar' : Even (((r + m : ℕ) : ℤ) - ((par h41 ((e0 ∘ sw h41) ∘ sw h42) : ℕ) : ℤ)) := by
    have : par h41 ((e0 ∘ sw h41) ∘ sw h42) = (q + 1) % 2 := by
      unfold par
      rw [ia41, ib41, hE1, hE2, he2, he3, Nat.add_zero, Nat.mod_mod]
    rw [this]
    exact ar_par
  rw [hpar3]
  refine main_value ar_rm h42 (hasExpTop_Sm2 vA vB r m) hJ1 hJ2 hμ2 hH1 (frobMap hψ0 v) hw0
    (blockRotation_mem_SOset (n := 4) 2 (Real.pi / 2)) hμ1
    (coeff_kappa_CA ar_km hsgn)
    (fun j hj κ hκ => hwin v j (ar_j j hj) κ hκ) hpar' (fun g hg => ?_)
  simp only [hE2, hE3, he1, he3, zero_add]
  exact coeff_rot0_CA hg ar_s ar_m hsgn

/-- Two rank-two induced blocks of equal positive absolute weight, with
exponent gap one, admit the first lower-root equation. -/
def RealDoubleWallStandard : Prop :=
  ∀ (d e : ComplexCharacterData) (q : ℕ), d.weight.natAbs = q → e.weight.natAbs = q →
    0 < q → d.exponent - e.exponent = 1 → RootFunctional (pair d e) (adjacentExponents d e q) h40 1

#check RealDoubleWallStandard

theorem realDoubleWallStandard : RealDoubleWallStandard := by
  intro d e q hd he hq hde
  obtain ⟨μ0, e0, hψ0, he0, he1, he2, he3, hμ0p, hμ0m⟩ :=
    exists_flat_CA d e 1 (m := q + 1) (by omega)
  have hx : ∀ i : Fin 4, expo (fun i : Fin 4 =>
      realPositionExponent [RealBlock.induced d, RealBlock.induced e] (i : ℕ) +
        (((4 : ℕ) : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)) i =
      realPositionExponent [RealBlock.induced d, RealBlock.induced e] (i : ℕ) := fun i => by
    simp only [expo]
    ring
  obtain ⟨μ1, hrec1, hsym1, hμ1⟩ := exists_tail_mult (B := q - 1)
    (ε := (q + 1 + 1) % 2) (by omega) (j := -((q + 1 - 1 % 2 : ℕ) : ℤ))
    (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    (by rw [Int.even_iff]; omega)
  rw [hd] at he0
  rw [he] at he2
  refine adjacent_test hd he hq rfl (r := 0) rfl (m := q + 1) (by omega) hde hψ0
    ?_ ?_ ?_ ?_ he0 he1 he2 he3 hμ0p hμ0m hrec1 hsym1 hμ1
  · rw [hx, ← hd]; rfl
  · rw [hx, ← hd]; rfl
  · rw [hx, ← he]; rfl
  · rw [hx, ← he]; rfl

end Langlands.NormalizedIntertwining.Archimedean.Wall

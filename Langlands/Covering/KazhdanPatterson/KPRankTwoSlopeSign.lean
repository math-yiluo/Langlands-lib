import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransfer
import Langlands.Covering.KazhdanPatterson.KPStarFactorStability

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter LocalClassField
open scoped _root_.Topology

open private nearby_square_ratio from Langlands.Covering.KazhdanPatterson.KPStarFactorStability

namespace RankTwoSlope

variable {F : Type} [Field F]

private def mat (p : F × F) : Matrix (Fin 2) (Fin 2) F := !![p.1, 1; p.2, p.1]

private theorem root_power {E : Type} [Field E] (i : F →+* E) (p : F × F)
    {b : E} (hb : b ^ 2 = i p.2) (n : ℕ) :
    (i p.1 + b) ^ n = i ((mat p ^ n) 0 0) + i (kpRankTwoSlope n p) * b := by
  change (i p.1 + b) ^ n = i ((mat p ^ n) 0 0) + i ((mat p ^ n) 0 1) * b
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat]
    rw [← hb]
    ring

theorem halfTrace_eq_zero [CharZero F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) {p : F × F} (hd : ¬ IsSquare p.2)
    (hs : kpRankTwoSlope n p = 0) : p.1 = 0 := by
  let E := AlgebraicClosure F
  let i := algebraMap F E
  have := charZero_of_injective_algebraMap i.injective
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (i p.2) (show 0 < 2 by decide)
  have hnot (a : F) : b ≠ i a := by
    intro h
    apply hd
    refine ⟨a, i.injective ?_⟩
    rw [map_mul, ← h, ← hb, sq]
  have hne : i p.1 - b ≠ 0 := sub_ne_zero.mpr (hnot _).symm
  have hr : ((i p.1 + b) / (i p.1 - b)) ^ n = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hne), sub_eq_add_neg,
      root_power i p hb, root_power i p ((neg_sq b).trans hb), hs, map_zero, zero_mul, zero_mul]
  obtain ⟨ζ,hζ⟩ := hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  obtain ⟨k, -, hk⟩ := (hp.map_of_injective i.injective).eq_pow_of_pow_eq_one hr
  let r := ζ ^ k
  have he : i r * (i p.1 - b) = i p.1 + b := by
    rw [show i r = _ from (map_pow i ζ k).trans hk, div_mul_cancel₀ _ hne]
  by_cases h : i r + 1 = 0
  · apply i.injective
    rw [map_zero]
    linear_combination ((i p.1 - b) * h - he) / 2
  apply False.elim (hnot ((r - 1) * p.1 / (r+1)) ?_)
  rw [map_div₀, map_mul, map_sub, map_add, map_one, eq_div_iff h]
  linear_combination -he

private def coeff (p : F × F) : ℕ → F
  | 0 => 0
  | k + 1 => (mat p ^ (2*k)) 0 0 + (p.1 ^ 2 + p.2) * coeff p k

private theorem slope_even (k : ℕ) (p : F × F) :
    kpRankTwoSlope (2*k) p = 2*p.1 * coeff p k := by
  change (mat p ^ (2*k)) 0 1 = _
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, Nat.mul_succ, pow_add]
    have he : mat p ^ 2 = !![p.1^2+p.2, 2*p.1; 2*p.1*p.2, p.1^2+p.2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [he, Matrix.mul_apply, Fin.sum_univ_two, ih]
    simp
    ring

private theorem coeff_zero (k : ℕ) (d : F) :
    coeff (0,d) (k+1) = ((k+1 : ℕ) : F) * d ^ k := by
  have he (j : ℕ) : (mat (0,d) ^ (2*j)) 0 0 = d ^ j := by
    have hs : mat (0,d) ^ 2 = d • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i l
      fin_cases i <;> fin_cases l <;> simp [mat, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_mul, hs, smul_pow]
    simp
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [coeff, he, ih, pow_succ]
    push_cast
    simp
    ring

private theorem continuous_coeff [TopologicalSpace F] [IsTopologicalRing F] (k : ℕ) :
    Continuous (fun p : F × F => coeff p k) := by
  have hm : Continuous (mat (F := F)) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [coeff]
    exact (((continuous_apply _).comp ((continuous_apply _).comp (hm.pow _)))).add
      (((continuous_fst.pow 2).add continuous_snd).mul ih)

end RankTwoSlope

/-- The trace vanishes at a nonsplit singular power. The variable quadratic sign
cancels the symbol of the slope near that parameter. -/
def KPRankTwoSlopeSignStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n],
    Even n → (primitiveRoots n F).Nonempty →
    ∀ p : F × F, ¬ IsSquare p.2 → kpRankTwoSlope n p = 0 →
    p.1 = 0 ∧ ∃ c : ℤˣ, ∀ᶠ q in 𝓝 p, kpRankTwoSlope n q ≠ 0 →
      kpQuadraticEntrySign (-(q.1 ^ 2 - q.2)) (2*q.1) *
        kpQuadraticEntrySign p.2 (kpRankTwoSlope n q) = c

open RankTwoSlope in
theorem kpRankTwoSlopeSign : KPRankTwoSlopeSignStatement := by
  intro F _ _ _ _ _ n hn he hζ p hd hs
  have ha := halfTrace_eq_zero hζ hd hs
  refine ⟨ha, ?_⟩
  have hd0 : p.2 ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  obtain ⟨m, hm⟩ := he.two_dvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by
    intro h
    apply NeZero.ne n
    simp [hm,h])
  let C := fun q : F × F => coeff q (k+1)
  have hC : C p ≠ 0 := by
    have heq : p = (0,p.2) := Prod.ext ha rfl
    dsimp only [C]
    rw [heq, coeff_zero]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero _ hd0)
  refine ⟨kpQuadraticEntrySign p.2 (C p), ?_⟩
  have hd' : Tendsto (fun q : F × F => -(q.1 ^ 2 - q.2)) (𝓝 p) (𝓝 p.2) := by
    have H : Continuous (fun q : F × F => -(q.1 ^ 2 - q.2)) := by fun_prop
    simpa only [ha, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_neg] using H.tendsto p
  have hC' : Tendsto C (𝓝 p) (𝓝 (C p)) := (continuous_coeff _).tendsto _
  filter_upwards [hd'.eventually (nearby_square_ratio hd0),
    kpQuadraticEntrySign_eventually hd0 hC tendsto_const_nhds hC'] with q hq hconst
  intro hB
  obtain ⟨t,ht⟩ := hq
  have hD : -(q.1 ^ 2 - q.2) ≠ 0 := ht.symm ▸ mul_ne_zero hd0 (pow_ne_zero _ t.ne_zero)
  have hB' : kpRankTwoSlope n q = 2*q.1 * C q := by rw [hm, slope_even]
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (hB' ▸ hB : 2*q.1 * C q ≠ 0)
  have hu : Units.mk0 (-(q.1 ^ 2 - q.2)) hD = Units.mk0 p.2 hd0 * t ^ 2 := Units.ext ht
  have hv : Units.mk0 (kpRankTwoSlope n q) hB = Units.mk0 (2*q.1) hx * Units.mk0 (C q) hy :=
    Units.ext hB'
  rw [← hconst, kpQuadraticEntrySign, dite_eq_left ⟨hD,hx⟩,
    kpQuadraticEntrySign, dite_eq_left ⟨hd0,hB⟩, kpQuadraticEntrySign, dite_eq_left ⟨hd0,hy⟩,
    hu, hv, hilbertSymbol_mul_sq_left, ← map_mul, ← mul_assoc, ← sq, map_mul,
    hilbertSymbol_sq_right, one_mul]

end Langlands.KazhdanPatterson

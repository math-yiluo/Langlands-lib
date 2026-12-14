import Langlands.BaseChange.Unitary.SimilitudeStableParameter
import Langlands.BaseChange.Unitary.SimilitudeLevelCharacter

/-! # Partial sums of diagonal orders under the torus norm -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The diagonal orders have nonnegative partial sums and total zero in each component. -/
def HasPositiveOrders (t : C.T) : Prop :=
  (∀ w (k : ℕ), 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), C.diagonalOrd t w i) ∧
  ∀ w, ∑ i, C.diagonalOrd t w i = 0

private theorem weighted_sum_nonneg (d : Fin n → ℤ) (c : Fin n → ℝ)
    (hp : ∀ k : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), d i)
    (hz : ∑ i, d i = 0) (hc : Antitone c) : 0 ≤ ∑ i, c i * (d i : ℝ) := by
  let s (k : ℕ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (d i : ℝ)
  let g (k : ℕ) : ℝ := if h : k < n then c ⟨k, h⟩ else 0
  have hs (k) : 0 ≤ s k := by unfold s; exact_mod_cast hp k
  have hs0 : s 0 = 0 := by simp [s]
  have hsn : s n = 0 := by simpa [s] using congrArg (Int.cast : ℤ → ℝ) hz
  have hstep (i : Fin n) : s (i.val + 1) = s i.val + d i := by
    have he : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    unfold s
    rw [he, Finset.sum_insert (by simp), add_comm]
  have ht : ∑ i : Fin n, (g (i.val+1) * s (i.val+1) - g i.val * s i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => g (k+1) * s (k+1) - g k * s k),
      Finset.sum_range_sub (fun k => g k * s k), hs0, hsn]
    ring
  rw [← ht]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : g i.val = c i := dite_eq_left i.isLt
  have hle : g (i.val+1) * s (i.val+1) ≤ c i * s (i.val+1) := by
    by_cases h : i.val + 1 < n
    · rw [show g (i.val+1) = c ⟨_, h⟩ from dite_eq_left h]
      exact mul_le_mul_of_nonneg_right (hc (by exact Nat.le_succ _)) (hs _)
    · rw [show i.val+1 = n by omega, hsn, mul_zero, mul_zero]
  rw [he]
  apply le_trans (sub_le_sub hle (le_refl _))
  rw [hstep]
  linarith

private theorem orders_integral_iff (t : C.T) (s : Finset (Fin n)) :
    (∀ w, ValuativeRel.valuation (C.unitary.B w)
        ((∏ i ∈ s, (C.torusDiagonal t i : C.M)) w) ≤ 1) ↔
      ∀ w, 0 ≤ ∑ i ∈ s, C.diagonalOrd t w i := by
  refine forall_congr' fun w => ?_
  let T := C.unitary.localData w
  let x (i : Fin n) := (C.torusDiagonal t i : C.M) w
  have hx (i) : x i ≠ 0 := C.toPi_diag_ne_zero t w i
  have he (u : Finset (Fin n)) : T.ord (∏ i ∈ u, x i) = ∑ i ∈ u, C.diagonalOrd t w i := by
    induction u using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, T.ord_one]
    | cons a u ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, T.ord_mul (hx a)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hx i), ih]
      rfl
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  rw [Finset.prod_apply, ← he]
  change (∏ i ∈ s, x i) ∈ T.Integers ↔ _
  rw [← T.normalizedAbs_le_one_iff_mem_integers,
    T.normalizedAbs_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i),
    zpow_le_one_iff_right₀ hq, neg_nonpos]

theorem hasPositiveOrders_mul {t u : C.T} (ht : C.HasPositiveOrders t)
    (hu : C.HasPositiveOrders u) : C.HasPositiveOrders (t * u) := by
  constructor
  · intro w k
    simp only [C.diagonalOrd_mul_apply, Finset.sum_add_distrib]
    exact add_nonneg (ht.1 w k) (hu.1 w k)
  · intro w
    simp only [C.diagonalOrd_mul_apply, Finset.sum_add_distrib, ht.2 w, hu.2 w, add_zero]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Antidominant characters pair nonnegatively with these orders. -/
theorem mu_nonneg_of_positiveOrders (h2 : IsUnit (2 : S))
    {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}
    (hR : C.HasMatrixRootData T R (C.fullMatrixChart h2).incl none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hχ : R.IsAntidominant χ)
    (t : C.T) (ht : C.HasPositiveOrders t) :
    0 ≤ T.mu χ (T.valuation t).toAdd := by
  classical
  let _ := Fintype.ofFinite C.unitary.W
  let M := C.fullMatrixChart h2
  obtain ⟨κ, hκ⟩ := M.exists_mu_eq_sum T χ
  rw [hκ, Fintype.sum_prod_type]
  have hv (w i) : M.latticeOrd T w i (T.valuation t).toAdd = C.diagonalOrd t w i :=
    M.latticeOrd_valuation T t w i
  simp only [hv]
  refine Finset.sum_nonneg fun w _ => weighted_sum_nonneg (C.diagonalOrd t w)
    (fun i => M.lambda T χ (w, i) / 2 + κ w) (ht.1 w) (ht.2 w) ?_
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have h := M.lambda_le_of_isPositiveEntry T R hR χ hχ (e := (w,i,j))
    ⟨hij, by simp⟩
  exact add_le_add (div_le_div_of_nonneg_right h (by norm_num)) le_rfl

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

omit [NeZero n] in
private theorem orders_nonneg_of_extend {t : D.base.T} {u : D.upper.T}
    (hu : u.val = D.baseChange t.val) (s : Finset (Fin n))
    (hs : ∀ w, 0 ≤ ∑ i ∈ s, D.upper.diagonalOrd u w i) :
    ∀ w, 0 ≤ ∑ i ∈ s, D.base.diagonalOrd t w i := by
  rw [← D.base.orders_integral_iff, ← D.coefficientExtend_integral_iff, map_prod]
  have he (i) : D.coefficientExtend (D.base.torusDiagonal t i : D.base.M) =
      (D.upper.torusDiagonal u i : D.upper.M) := by
    rw [D.upper.torusDiagonal_apply, hu]
    rfl
  simp only [he]
  exact (D.upper.orders_integral_iff u s).mpr hs

/-- The torus norm preserves nonnegative partial sums with total zero. -/
theorem hasPositiveOrders_torusNorm (t : D.upper.T) (ht : D.upper.HasPositiveOrders t) :
    D.base.HasPositiveOrders (D.torusNorm t) := by
  let σ : MulAut D.upper.T := D.cyclicBorelAction.torusAutomorphism
  have hp (d : ℕ) : D.upper.HasPositiveOrders ((σ ^ d) t) := by
    induction d with
    | zero => simpa only [pow_zero, MulAut.one_apply] using ht
    | succ d ih =>
      rw [pow_succ', MulAut.mul_apply]
      have he (w) : ∃ v, D.upper.diagonalOrd (σ ((σ ^ d) t)) w =
          D.upper.diagonalOrd ((σ ^ d) t) v := by
        obtain ⟨v, hv⟩ := D.exists_diagonalOrd_torusAutomorphism w
        exact ⟨v, funext (hv _)⟩
      constructor
      · intro w k
        obtain ⟨v, hv⟩ := he w
        rw [hv]
        exact ih.1 v k
      · intro w
        obtain ⟨v, hv⟩ := he w
        rw [hv]
        exact ih.2 v
  have hn (d : ℕ) : D.upper.HasPositiveOrders (orderedNorm σ d t) := by
    induction d with
    | zero => simp [SimilitudeModel.HasPositiveOrders, D.upper.diagonalOrd_one_apply]
    | succ d ih =>
      rw [orderedNorm_succ]
      exact D.upper.hasPositiveOrders_mul ih (hp d)
  let u := orderedNorm σ D.degree t
  have he : u.val = D.baseChange (D.torusNorm t).val := by
    rw [D.baseChange_torusNorm]
    exact orderedNorm_hom D.upper.T.subtype σ D.action (fun _ => rfl) D.degree t
  have hu : D.upper.HasPositiveOrders u := hn _
  constructor
  · exact fun w k => D.orders_nonneg_of_extend he _ (fun v => hu.1 v k) w
  intro w
  refine le_antisymm ?_ (D.orders_nonneg_of_extend he _ (fun v => (hu.2 v).ge) w)
  have hi : (u⁻¹ : D.upper.T).val = D.baseChange ((D.torusNorm t)⁻¹ : D.base.T).val := by
    rw [Subgroup.coe_inv, he, Subgroup.coe_inv, map_inv]
  have h := D.orders_nonneg_of_extend hi Finset.univ (fun v => by
    simp [D.upper.diagonalOrd_inv_apply, hu.2 v]) w
  simpa only [D.base.diagonalOrd_inv_apply, Finset.sum_neg_distrib, neg_nonneg] using h

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary

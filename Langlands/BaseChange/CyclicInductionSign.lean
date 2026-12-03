import Langlands.BaseChange.CyclicInductionResultant
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # The unramified sign in the Henniart–Herb transfer factor -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.Unramified

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

local notation "TF" => F.canonicalTopologicalData
local notation "TE" => E.canonicalTopologicalData

theorem ord_algEquiv (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (x : E.Carrier) :
    (TE).ord (σ x) = (TE).ord x := by
  have h := LocalClassField.residueDegree_mul_ord_relative_norm F E TF TE (σ x)
  rw [Algebra.norm_eq_of_algEquiv] at h
  have h' := LocalClassField.residueDegree_mul_ord_relative_norm F E TF TE x
  have hf : ((TE).residueDegree : ℤ) ≠ 0 := by exact_mod_cast (TE).residueDegree_pos.ne'
  exact mul_left_cancel₀ hf (h.symm.trans h')

private theorem ord_prod {ι : Type*} (s : Finset ι) (x : ι → E.Carrier)
    (hx : ∀ i ∈ s, x i ≠ 0) : (TE).ord (∏ i ∈ s, x i) = ∑ i ∈ s, (TE).ord (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(TE).ord_one]
  | @insert i s hi ih =>
    have h₁ : x i ≠ 0 := hx i (Finset.mem_insert_self _ _)
    have hs (j : ι) (hj : j ∈ s) : x j ≠ 0 := hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      (TE).ord_mul h₁ (Finset.prod_ne_zero_iff.mpr hs), ih hs]

theorem ord_minus_one_pow (k : ℕ) : (TE).ord ((-1 : E.Carrier) ^ k) = 0 := by
  have h := (TE).ord_mul (neg_ne_zero.mpr one_ne_zero : (-1 : E.Carrier) ≠ 0)
    (neg_ne_zero.mpr one_ne_zero : (-1 : E.Carrier) ≠ 0)
  rw [neg_mul_neg, one_mul, (TE).ord_one] at h
  have hzero : (TE).ord (-1 : E.Carrier) = 0 := by omega
  rw [← zpow_natCast (-1 : E.Carrier) k, (TE).ord_zpow, hzero, mul_zero]

section ResultantOrders

variable {d m : ℕ} (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (γ : GeneralLinear m E.Carrier)

private def resultantOrder (i j : Fin d) : ℤ :=
  (TE).ord (charpolyResultant (entrywiseAut (σ ^ i.val) m γ) (entrywiseAut (σ ^ j.val) m γ))

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier] in
private theorem resultantOrder_symm (i j : Fin d) :
    resultantOrder F E σ γ i j = resultantOrder F E σ γ j i := by
  unfold resultantOrder
  let x := entrywiseAut (σ ^ i.val) m γ
  let y := entrywiseAut (σ ^ j.val) m γ
  change (TE).ord (charpolyResultant x y) = (TE).ord (charpolyResultant y x)
  rw [charpolyResultant_swap x y]
  by_cases h : charpolyResultant y x = 0
  · simp [h]
  · rw [(TE).ord_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h,
      ord_minus_one_pow E, zero_add]

private theorem resultantOrder_shift [NeZero d] (hσ : IsCyclicAlgebra σ d) (a i j : Fin d) :
    resultantOrder F E σ γ (a + i) (a + j) = resultantOrder F E σ γ i j := by
  have hpow (x : Fin d) : σ ^ (a + x).val = (σ ^ a.val) * (σ ^ x.val) := by
    change σ ^ ((a.val + x.val) % d) = _
    simpa only [hσ.2.2.2.1, pow_add] using pow_mod_orderOf σ (a.val + x.val)
  simp only [resultantOrder, hpow, entrywiseAut_mul_apply, charpolyResultant_entrywiseAut]
  exact ord_algEquiv F E _ _

private theorem resultantOrder_row [NeZero d] (hσ : IsCyclicAlgebra σ d) (i : Fin d) :
    (∑ j ∈ ({i} : Finset (Fin d))ᶜ, resultantOrder F E σ γ i j) =
      ∑ j ∈ ({0} : Finset (Fin d))ᶜ, resultantOrder F E σ γ 0 j := by
  refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
  · intro j hj
    simpa only [Finset.mem_compl, Finset.mem_singleton, sub_eq_zero] using hj
  · intro j _ k _ hjk
    exact sub_left_injective hjk
  · intro k hk
    refine ⟨k + i, ?_, add_sub_cancel_right k i⟩
    simp only [Finset.mem_compl, Finset.mem_singleton] at hk ⊢
    intro h
    exact hk (add_right_cancel (h.trans (zero_add i).symm))
  · intro j _
    simpa only [add_zero, add_comm i (j - i), sub_add_cancel] using
      resultantOrder_shift F E σ γ hσ i 0 (j - i)

private theorem ord_cyclicResultantProduct_twice
    (b : Module.Basis (Fin d) F.Carrier E.Carrier) (hσ : IsCyclicAlgebra σ d)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) [NeZero d] :
    2 * (TE).ord (cyclicResultantProduct σ d γ) =
      (d : ℤ) * ∑ j ∈ ({0} : Finset (Fin d))ᶜ, resultantOrder F E σ γ 0 j := by
  let R (i j : Fin d) := charpolyResultant (entrywiseAut (σ ^ i.val) m γ)
    (entrywiseAut (σ ^ j.val) m γ)
  let a := resultantOrder F E σ γ (d := d)
  have hCop := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hγ).2
  have hR (i j : Fin d) (hij : i < j) : R i j ≠ 0 := Polynomial.resultant_ne_zero _ _ (hCop hij.ne)
  have hOrd : (TE).ord (cyclicResultantProduct σ d γ) = ∑ i, ∑ j ∈ Finset.Ioi i, a i j := by
    unfold cyclicResultantProduct
    rw [ord_prod E]
    · apply Finset.sum_congr rfl
      intro i _
      exact ord_prod E (Finset.Ioi i) (R i) (fun j hj => hR i j (Finset.mem_Ioi.mp hj))
    · intro i _
      exact Finset.prod_ne_zero_iff.mpr (fun j hj => hR i j (Finset.mem_Ioi.mp hj))
  calc
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (a j i + a i j) := by
      rw [hOrd, two_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [show a j i = a i j from resultantOrder_symm F E σ γ j i]
    _ = ∑ i, ∑ j ∈ ({i} : Finset (Fin d))ᶜ, a j i :=
      Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag a
    _ = ∑ _ : Fin d, ∑ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← resultantOrder_row F E σ γ hσ i]
      exact Finset.sum_congr rfl fun j _ => resultantOrder_symm F E σ γ j i
    _ = _ := by
      change (∑ _ : Fin d, ∑ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j) =
        (d : ℤ) * ∑ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ResultantOrders

private theorem pow_sum_order_two {k : ℕ} (hk : 0 < k) [NeZero (2 * k)]
    (a : Fin (2 * k) → ℤ) (ha : ∀ j, a (-j) = a j)
    (z : Circle) (hz : z ^ 2 = 1) :
    z ^ (∑ j ∈ ({0} : Finset (Fin (2 * k)))ᶜ, a j) = z ^ a ⟨k, by omega⟩ := by
  classical
  let c : Fin (2 * k) := ⟨k, by omega⟩
  let s : Finset (Fin (2 * k)) := ({0, c} : Finset (Fin (2 * k)))ᶜ
  have hc : c ≠ 0 := by
    intro h
    have hr := congrArg Fin.val h
    change k = 0 at hr
    omega
  have hcNeg : -c = c := by
    apply neg_eq_iff_add_eq_zero.mpr
    apply Fin.ext
    change (k + k) % (2 * k) = 0
    rw [← two_mul, Nat.mod_self]
  have hFixed {j : Fin (2 * k)} (hj : -j = j) : j = 0 ∨ j = c := by
    have h := congrArg Fin.val (neg_eq_iff_add_eq_zero.mp hj)
    change (j.val + j.val) % (2 * k) = 0 at h
    have hlt : j.val < 2 * k := j.isLt
    by_cases h₂ : j.val + j.val < 2 * k
    · left
      rw [Nat.mod_eq_of_lt h₂] at h
      apply Fin.ext
      change j.val = 0
      omega
    · right
      have he : j.val + j.val = j.val + j.val - (2 * k) + (2 * k) := by omega
      have hRem : j.val + j.val - (2 * k) < 2 * k := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hRem] at h
      apply Fin.ext
      change j.val = k
      omega
  have hProd : (∏ j ∈ s, z ^ a j) = 1 := by
    refine Finset.prod_involution (fun j _ => -j) ?_ ?_ ?_ ?_
    · intro j _
      rw [ha, ← mul_zpow, ← pow_two, hz, one_zpow]
    · intro j hj _ hfix
      have hn : j ≠ 0 ∧ j ≠ c := by simpa [s] using hj
      exact (hFixed hfix).elim hn.1 hn.2
    · intro j hj
      have hn : j ≠ 0 ∧ j ≠ c := by simpa [s] using hj
      exact show -j ∈ s from by
        simpa [s, neg_eq_iff_eq_neg, hcNeg] using hn
    · intro j _
      exact neg_neg j
  have hs : ({0} : Finset (Fin (2 * k)))ᶜ = insert c s := by
    ext j
    by_cases h : j = c
    · subst j
      simp [hc]
    · simp [s, h]
  have hcS : c ∉ s := by simp [s]
  have hExponent (t : Finset (Fin (2 * k))) : z ^ (∑ j ∈ t, a j) = ∏ j ∈ t, z ^ a j := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]
  rw [hExponent, hs, Finset.prod_insert hcS, hProd, mul_one]

/-- In odd cyclic degree the second transfer factor is one. In degree `2k`
it is the sign given by the order of the resultant with the order-two conjugate. -/
def CyclicInductionSignStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (d m : ℕ) (b : Module.Basis (Fin d) F.Carrier E.Carrier) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier),
      IsCyclicAlgebra σ d →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (e : E.Carrier), LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
      σ e = (-1) ^ (m * (d - 1)) * e →
    ∀ (γ : GeneralLinear m E.Carrier), IsRegularSemisimple (restrictionEmbedding b m γ) →
      (∀ k : ℕ, d = 2 * k + 1 → inductionTransferFactorTwo κ σ d e γ = 1) ∧
      ∀ k : ℕ, d = 2 * k → inductionTransferFactorTwo κ σ d e γ =
        (-1 : ℂ) ^ E.canonicalTopologicalData.ord
          (charpolyResultant γ (entrywiseAut (σ ^ k) m γ))

set_option maxHeartbeats 2000000 in
theorem cyclicInductionSign : CyclicInductionSignStatement.{u, v} := by
  intro p _ F E _ _ _ he d m b σ hσ κ hκ e heunit heEig γ hγ
  let : NeZero d := ⟨hσ.pos.ne'⟩
  let z := κ F.canonicalTopologicalData.uniformizerUnit
  let n := E.canonicalTopologicalData.ord (cyclicResultantProduct σ d γ)
  have hFactor : inductionTransferFactorTwo κ σ d e γ = ((z ^ n : Circle) : ℂ) :=
    cyclicInductionResultant p F E he d m b σ hσ κ hκ e heunit heEig γ hγ
  have hz : orderOf z = d := (orderOf_kappa_uniformizer F E κ he hκ).trans hσ.2.1
  have hPow : z ^ d = 1 := by rw [← hz, pow_orderOf_eq_one]
  have hOrd := ord_cyclicResultantProduct_twice F E σ γ b hσ hγ
  let a (j : Fin d) := resultantOrder F E σ γ (0 : Fin d) j
  let S := ∑ j ∈ ({0} : Finset (Fin d))ᶜ, a j
  change 2 * n = (d : ℤ) * S at hOrd
  refine ⟨?_, ?_⟩
  · intro k hd
    have hd' : (d : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hd
    have hdiv : (d : ℤ) ∣ n := ⟨n - k * S, by
      calc n = (d : ℤ) * n - (k : ℤ) * (2 * n) := by rw [hd']; ring
        _ = _ := by rw [hOrd]; ring⟩
    rw [hFactor, (orderOf_dvd_iff_zpow_eq_one (x := z)).mp (hz.symm ▸ hdiv), Circle.coe_one]
  · intro k hd
    subst hd
    have hk : 0 < k := by have := hσ.pos; omega
    have hn : n = (k : ℤ) * S := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hOrd
    have hPair (j : Fin (2 * k)) : a (-j) = a j := by
      have h : resultantOrder F E σ γ j 0 = a (-j) := by
        simpa only [add_zero, add_neg_cancel, a] using
          resultantOrder_shift F E σ γ hσ j 0 (-j)
      exact h.symm.trans (resultantOrder_symm F E σ γ j 0)
    have hSquare : (z ^ k) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm k 2, hPow]
    have hne : (z ^ k : Circle) ≠ 1 := by
      intro h
      have hdvd := orderOf_dvd_of_pow_eq_one h
      rw [hz] at hdvd
      exact (Nat.not_dvd_of_pos_of_lt hk (by omega)) hdvd
    have hNegative : ((z ^ k : Circle) : ℂ) = -1 := by
      have hsq : (((z ^ k : Circle) : ℂ)) ^ 2 = 1 := by
        rw [← Circle.coe_pow, hSquare, Circle.coe_one]
      exact (sq_eq_one_iff.mp hsq).resolve_left (fun h => hne (Subtype.ext h))
    rw [hFactor, hn, zpow_mul, zpow_natCast,
      pow_sum_order_two hk a hPair (z ^ k) hSquare, Circle.coe_zpow, hNegative]
    simp [a, resultantOrder, entrywiseAut_one_apply]

end Langlands.BaseChange

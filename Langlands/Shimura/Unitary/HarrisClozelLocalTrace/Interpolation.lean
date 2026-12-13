import Langlands.Group.GL.CartanProof
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Eval
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Displacement

/-!
# Polynomial estimates and samples in the fixed field
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear.Iwasawa Finset _root_.Polynomial

variable {E Γ ι : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation E Γ} {π : Eˣ} (hp : IsUniformizingElement v π)

lemma line_degree (P : MvPolynomial ι E) :
    ∃ D : ℕ, ∀ A B : ι → E, ∃ f : E[X], f.natDegree ≤ D ∧
      ∀ z : E, f.eval z = MvPolynomial.eval (fun i => A i + z * B i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ _ => ⟨C a,by simp,by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨d,h⟩ := hp
    obtain ⟨e,k⟩ := hq
    refine ⟨max d e, fun A B => ?_⟩
    obtain ⟨f,hf,he⟩ := h A B
    obtain ⟨g,hg,hg'⟩ := k A B
    exact ⟨f+g,natDegree_add_le _ _ |>.trans (max_le_max hf hg),by simp [he,hg']⟩
  | mul_X p i hp =>
    obtain ⟨d,h⟩ := hp
    refine ⟨d+1, fun A B => ?_⟩
    obtain ⟨f,hf,he⟩ := h A B
    refine ⟨f * (C (A i) + X * C (B i)),natDegree_mul_le.trans (add_le_add hf ?_),by
      intro z
      rw [eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C,he,map_mul,MvPolynomial.eval_X]⟩
    apply (natDegree_add_le _ _).trans
    simp only [natDegree_C, max_le_iff]
    exact ⟨by omega, natDegree_mul_le.trans (by simp)⟩

include hp in
lemma polynomial_estimate (P : MvPolynomial ι E) (R : ℤ) :
    ∃ s : ℤ, ∀ (r : ℤ) (x y : ι → E), (∀ i, v (x i) ≤ v (π : E)^R) →
      (∀ i, v (y i) ≤ v (π : E)^R) → (∀ i, v (x i - y i) ≤ v (π : E)^(R+r)) →
      v (MvPolynomial.eval x P) ≤ v (π : E)^s ∧
      v (MvPolynomial.eval x P - MvPolynomial.eval y P) ≤ v (π : E)^(s+r) := by
  have hz := valuation_pos v π
  have hanti := (zpow_right_strictAnti₀ hz hp.1).antitone
  induction P using MvPolynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · exact ⟨0,by simp [ha]⟩
    obtain ⟨s,hs⟩ := hp.2 a ha
    exact ⟨s,by simp [hs]⟩
  | add p q hp' hq =>
    obtain ⟨s,h⟩ := hp'
    obtain ⟨t,k⟩ := hq
    refine ⟨min s t,fun r x y hx hy hd => ?_⟩
    obtain ⟨h1,h2⟩ := h r x y hx hy hd
    obtain ⟨h3,h4⟩ := k r x y hx hy hd
    rw [map_add (MvPolynomial.eval x),map_add (MvPolynomial.eval y),add_sub_add_comm]
    exact ⟨(v.map_add _ _).trans (max_le (h1.trans (hanti (min_le_left _ _)))
      (h3.trans (hanti (min_le_right _ _)))),(v.map_add _ _).trans
      (max_le (h2.trans (hanti (by omega))) (h4.trans (hanti (by omega))))⟩
  | mul_X p i hp' =>
    obtain ⟨s,h⟩ := hp'
    refine ⟨s+R,fun r x y hx hy hd => ?_⟩
    obtain ⟨h1,h2⟩ := h r x y hx hy hd
    simp only [map_mul,MvPolynomial.eval_X]
    constructor
    · rw [zpow_add₀ hz.ne']
      exact mul_le_mul' h1 (hx i)
    · rw [show MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        MvPolynomial.eval x p * (x i-y i) + (MvPolynomial.eval x p-MvPolynomial.eval y p)*y i by ring]
      apply (v.map_add _ _).trans
      rw [map_mul,map_mul]
      apply max_le
      · rw [add_assoc,zpow_add₀ hz.ne']
        exact mul_le_mul' h1 (hd i)
      rw [add_right_comm,zpow_add₀ hz.ne']
      exact mul_le_mul' h2 (hy i)

lemma sample_bound {f : E[X]} {s : ι → E} {D : ℕ} (hf : f.natDegree ≤ D)
    {H R : ℤ} (h0 : ∀ i, s i ≠ 0) (h1 : ∀ i, v (s i) ≤ 1)
    (hsep : ∀ i j, i ≠ j → v (π : E)^H ≤ v (s i - s j))
    (J : Finset ι) (hJ : J.card = D+1)
    (he : ∀ i ∈ J, v (f.eval (s i)⁻¹) ≤ v (π : E)^R) :
    v (f.eval 0) ≤ v (π : E)^(R + D * (-H)) := by
  classical
  have hz := valuation_pos v π
  have hi : Function.Injective s := by
    intro i j h
    by_contra hn
    have hl := hsep i j hn
    rw [h,sub_self,map_zero] at hl
    exact (zpow_pos hz H).not_ge hl
  let w := fun i => (s i)⁻¹
  have hw : Set.InjOn w J := (inv_injective.comp hi).injOn
  have hdeg : f.degree < J.card := degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree < J.card by omega))
  have he' (i j : ι) (hn : j ≠ i) :
      v ((Lagrange.basisDivisor (w i) (w j)).eval 0) ≤ v (π : E)^(-H) := by
    have ht := hsep i j hn.symm
    have hn' := sub_ne_zero.mpr (hi.ne hn.symm)
    have he : (Lagrange.basisDivisor (w i) (w j)).eval 0 = s i / (s i - s j) := by
      simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,w]
      rw [inv_sub_inv (h0 i) (h0 j)]
      have hn'' := sub_ne_zero.mpr (hi.ne hn)
      field_simp [h0 i,h0 j]
      ring
    rw [he,map_div₀,zpow_neg,div_eq_mul_inv]
    exact mul_le_of_le_one_of_le (h1 i) (inv_anti₀ (zpow_pos hz _) ht)
  conv_lhs => rw [Lagrange.eq_interpolate hw hdeg,Lagrange.interpolate_apply,eval_finsetSum]
  apply Valuation.map_sum_le v
  intro i hi'
  rw [eval_mul,eval_C,map_mul,zpow_add₀ hz.ne']
  apply mul_le_mul' (he i hi')
  rw [Lagrange.basis,eval_prod,map_prod,mul_comm (D:ℤ),zpow_mul,zpow_natCast,
    ← show (J.erase i).card = D by rw [card_erase_of_mem hi',hJ]; omega,← prod_const]
  exact prod_le_prod fun j hj => he' i j (mem_erase.mp hj).1

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear.Iwasawa ValuativeRel

variable {k E : Type} [Field k] [Field E] [Algebra k E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [TopologicalSpace k] [IsModuleTopology k E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

abbrev Digits (h : ℕ) := Fin h → Bool

include hp hc in
lemma samples (h : ℕ) : ∃ s : Digits h → E,
    (∀ i, c (s i) = s i) ∧
    (∀ i, valuation E (π : E)^(2*(h:ℤ)) ≤ valuation E (s i)) ∧
    (∀ i, valuation E (s i) ≤ 1) ∧
    (∀ i j, i ≠ j → valuation E (π : E)^(2*(h:ℤ)) ≤ valuation E (s i - s j)) := by
  let b := (π : E) * c (π : E)
  let v := valuation E
  have hb : v b = v (π : E) ^ (2 : ℤ) := by
    simp only [b,v,map_mul,val_c c hc]; norm_num [sq]
  have hb' : v b < 1 := by
    rw [hb]
    exact zpow_lt_one₀ (valuation_pos v π) hp.1 (by decide)
  induction h with
  | zero =>
    refine ⟨fun _ => 1,by simp,by simp,by simp,fun i j h => (h (Subsingleton.elim _ _)).elim⟩
  | succ h ih =>
    obtain ⟨s,hc',hl,hu,hs⟩ := ih
    let tail := fun i : Digits (h+1) => fun j : Fin h => i j.succ
    let t := fun i => b * s (tail i)
    let f := fun i : Digits (h+1) => if i 0 then 1 + t i else t i
    have ht (i) : v (t i) < 1 := by
      unfold t
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_of_le_one le_rfl (hu _)) hb'
    have he (i) : v (1+t i) = 1 := by
      rw [v.map_add_eq_of_lt_left (by rw [map_one]; exact ht i),map_one]
    have hpow : v (π : E)^(2*((h+1 : ℕ):ℤ)) = v b * v (π : E)^(2*(h:ℤ)) := by
      rw [hb,← zpow_add₀ (valuation_pos v π).ne', show 2*((h+1 : ℕ):ℤ) = 2+2*(h:ℤ) by omega]
    have hp' : v (π : E)^(2*((h+1 : ℕ):ℤ)) ≤ 1 := by
      exact zpow_le_one₀ (valuation_pos v π) hp.1.le (by omega)
    refine ⟨f,?_,?_,?_,?_⟩
    · have hbc : c b = b := by simp [b,hc,mul_comm]
      intro i
      unfold f t
      split <;> simp only [map_add,map_one,map_mul,hbc,hc']
    · intro i
      unfold f
      split
      · exact hp'.trans_eq (he i).symm
      rw [hpow]
      unfold t
      conv_rhs => rw [map_mul]
      exact mul_le_mul' le_rfl (hl _)
    · intro i
      unfold f
      split
      · exact (he i).le
      exact (ht i).le
    · intro i j hij
      by_cases h : i 0 = j 0
      · have ht' : tail i ≠ tail j := by
          intro h'
          apply hij
          funext u
          cases u using Fin.cases with
          | zero => exact h
          | succ u => exact congrFun h' u
        have he' : f i - f j = b * (s (tail i) - s (tail j)) := by
          simp only [f,h,t,mul_sub]
          split <;> abel
        rw [he',hpow]
        conv_rhs => rw [map_mul]
        exact mul_le_mul' le_rfl (hs _ _ ht')
      have hn : v (f i - f j) = 1 := by
        unfold f
        split_ifs with hi hj hj
        · exact (h (hi.trans hj.symm)).elim
        · rw [v.map_sub_eq_of_lt_left (by rw [he]; exact ht j),he]
        · rw [v.map_sub_eq_of_lt_right (by rw [he]; exact ht i),he]
        · exact (h ((Bool.eq_false_iff.mpr hi).trans (Bool.eq_false_iff.mpr hj).symm)).elim
      exact hp'.trans_eq hn.symm

end Langlands.Shimura.ClozelPadicPlace.Lattice

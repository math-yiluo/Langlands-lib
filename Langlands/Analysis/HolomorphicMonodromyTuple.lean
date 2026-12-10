import Langlands.Analysis.HolomorphicMonodromyFactor
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Finset.NoncommProd

/-! # Complex powers of commuting monodromy blocks -/

noncomputable section

open scoped BigOperators
open Function

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℂ A]

omit [Fintype ι] in
private theorem pairwise_blockPowers (χ : ι → ℂ) (N : ι → A) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) (s : ι → ℂ) (t : Finset ι) :
    (↑t : Set ι).Pairwise (Commute on (fun i => monodromyBlockPower (χ i) (N i) (d i) (s i))) :=
  fun i _ j _ _ => commute_monodromyBlockPower _ _ (hcomm i j) _ _ _ _

/-- Multiply the holomorphic powers of the blocks associated to each coordinate. -/
def monodromyTuplePower (χ : ι → ℂ) (N : ι → A) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) (s : ι → ℂ) : A :=
  Finset.univ.noncommProd (fun i => monodromyBlockPower (χ i) (N i) (d i) (s i))
    (pairwise_blockPowers χ N d hcomm s _)

theorem monodromyTuplePower_add {χ : ι → ℂ} {N : ι → A} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0)
    (s t : ι → ℂ) :
    monodromyTuplePower χ N d hcomm (s + t) =
      monodromyTuplePower χ N d hcomm s * monodromyTuplePower χ N d hcomm t := by
  have hcross : (↑(Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (monodromyBlockPower (χ i) (N i) (d i) (t i))
        (monodromyBlockPower (χ j) (N j) (d j) (s j)) :=
    fun i _ j _ _ => commute_monodromyBlockPower _ _ (hcomm i j) _ _ _ _
  simp only [monodromyTuplePower, ← Finset.noncommProd_mul_distrib _ _ _ _ hcross]
  exact Finset.noncommProd_congr rfl
    (fun i _ => monodromyBlockPower_add _ (hN i) (s i) (t i)) _

@[simp] theorem monodromyTuplePower_zero {χ : ι → ℂ} {N : ι → A} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0) :
    monodromyTuplePower χ N d hcomm 0 = 1 := by
  unfold monodromyTuplePower
  have h := Finset.noncommProd_eq_pow_card Finset.univ
    (fun i => monodromyBlockPower (χ i) (N i) (d i) ((0 : ι → ℂ) i))
    (pairwise_blockPowers χ N d hcomm 0 _) 1 (fun i _ => monodromyBlockPower_zero _ (hN i))
  simpa only [one_pow] using h

theorem monodromyTuplePower_neg_mul {χ : ι → ℂ} {N : ι → A} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0) (s : ι → ℂ) :
    monodromyTuplePower χ N d hcomm (-s) * monodromyTuplePower χ N d hcomm s = 1 := by
  rw [← monodromyTuplePower_add hcomm hN, neg_add_cancel, monodromyTuplePower_zero hcomm hN]

theorem monodromyTuplePower_single [DecidableEq ι] {χ : ι → ℂ} {N : ι → A} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0) (j : ι) (s : ℂ) :
    monodromyTuplePower χ N d hcomm (Pi.single j s) =
      monodromyBlockPower (χ j) (N j) (d j) s := by
  rw [monodromyTuplePower, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ j) _ _
    (pairwise_blockPowers χ N d hcomm (Pi.single j s) _)]
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i hi => by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), monodromyBlockPower_zero _ (hN i)]),
    one_pow, mul_one, Pi.single_eq_same]

section Normed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

theorem differentiable_monodromyTuplePower (χ : ι → ℂ) (N : ι → B) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) :
    Differentiable ℂ (monodromyTuplePower χ N d hcomm) := by
  classical
  have hd (t : Finset ι) : Differentiable ℂ fun s : ι → ℂ =>
      t.noncommProd (fun i => monodromyBlockPower (χ i) (N i) (d i) (s i))
        (pairwise_blockPowers χ N d hcomm s t) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.noncommProd_empty] using differentiable_const (c := (1 : B))
    | insert i t hi ih =>
      simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      exact ((differentiable_monodromyBlockPower (χ i) (N i) (d i)).comp
        (ContinuousLinearMap.proj i).differentiable).mul ih
  exact hd Finset.univ

end Normed

end Langlands.Analysis

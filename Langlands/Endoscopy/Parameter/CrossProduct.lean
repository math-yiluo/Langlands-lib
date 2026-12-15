import Langlands.Endoscopy.Parameter.BetaSign

/-! # The cross terms for a splitting of the Arthur summands -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor
universe u v
variable {m n t : ℕ}

/-- Split a symmetric product over unordered pairs into the two internal products
and one factor for every pair of indices from opposite sides. -/
theorem prod_Ioi_split {M : Type*} [CommMonoid M] (f : Fin t → Fin t → M)
    (hf : ∀ i j, f i j = f j i) (e : Fin m ⊕ Fin n ≃ Fin t) :
    (∏ i, ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i, ∏ j ∈ Finset.Ioi i, f (e (.inl i)) (e (.inl j))) *
      (∏ i, ∏ j ∈ Finset.Ioi i, f (e (.inr i)) (e (.inr j))) *
      (∏ i, ∏ j, f (e (.inl i)) (e (.inr j))) := by
  have ht : m + n = t := by simpa using Fintype.card_congr e
  subst t
  rw [← prod_Ioi_perm f hf (finSumFinEquiv.symm.trans e)]
  have he {k : ℕ} (i : Fin k) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  have hl (i j : Fin m) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
  have hr (i j : Fin n) : Fin.natAdd m i < Fin.natAdd m j ↔ i < j := by
    simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  have hlr (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  have hrl (i : Fin n) (j : Fin m) : ¬ Fin.natAdd m i < Fin.castAdd n j := (hlr j i).not_gt
  simp only [he, Finset.prod_filter, Fin.prod_univ_add, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    hl, hr, hlr, hrl, ite_true, ite_false, Finset.prod_const_one, Finset.prod_mul_distrib]
  ac_rfl

theorem sum_Ioi_split {M : Type*} [AddCommMonoid M] (f : Fin t → Fin t → M)
    (hf : ∀ i j, f i j = f j i) (e : Fin m ⊕ Fin n ≃ Fin t) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f i j) =
      (∑ i, ∑ j ∈ Finset.Ioi i, f (e (.inl i)) (e (.inl j))) +
      (∑ i, ∑ j ∈ Finset.Ioi i, f (e (.inr i)) (e (.inr j))) +
      (∑ i, ∑ j, f (e (.inl i)) (e (.inr j))) := by
  simpa using congrArg Multiplicative.toAdd (prod_Ioi_split
    (fun i j => Multiplicative.ofAdd (f i j)) (fun i j => congrArg _ (hf i j)) e)

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (s : QuadraticWeilLift F E) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {d : Fin t → ℕ} (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    (e : Fin m ⊕ Fin n ≃ Fin t)

/-- Product of modified gamma quotients between the positive and negative summands. -/
def crossProduct (z : ℂ) : ℂ :=
  ∏ i, ∏ j, s.classRatio.{u,v} (Y (e (.inl i))) (Y (e (.inr j))) ψ μ z

/-- Sum of the corresponding differences of orders. -/
def crossSum : ℤ :=
  ∑ i, ∑ j, s.classExponent.{u,v} (Y (e (.inl i))) (Y (e (.inr j)))

theorem classProduct_split (z : ℂ) :
    s.classProduct.{u,v} ψ μ Y z =
      s.classProduct.{u,v} ψ μ (d := fun i => d (e (.inl i))) (fun i => Y (e (.inl i))) z *
      s.classProduct.{u,v} ψ μ (d := fun i => d (e (.inr i))) (fun i => Y (e (.inr i))) z *
      s.crossProduct.{u,v} ψ μ Y e z := by
  apply prod_Ioi_split (fun i j => s.classRatio.{u,v} (Y i) (Y j) ψ μ z) _ e
  intro i j
  exact Quotient.inductionOn₂ (Y i) (Y j) fun A B => congrFun (s.pairRatio_comm A B ψ μ) z

theorem classSum_split :
    s.classSum.{u,v} Y =
      s.classSum.{u,v} (d := fun i => d (e (.inl i))) (fun i => Y (e (.inl i))) +
      s.classSum.{u,v} (d := fun i => d (e (.inr i))) (fun i => Y (e (.inr i))) +
      s.crossSum.{u,v} Y e := by
  apply sum_Ioi_split (fun i j => s.classExponent.{u,v} (Y i) (Y j)) _ e
  intro i j
  exact Quotient.inductionOn₂ (Y i) (Y j) fun A B => s.pairExponent_comm A B

theorem crossProduct_order {a : ℂ}
    (h : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    ExtendsAtZero (s.crossProduct.{u,v} ψ μ Y e) ((-1 : ℂ) ^ s.crossSum.{u,v} Y e) := by
  choose X hX hp using h
  rw [← funext hX]
  apply ExtendsAtZero.sign_prod Finset.univ (f := fun i z =>
    ∏ j, s.pairRatio.{u,v} (X (e (.inl i))) (X (e (.inr j))) ψ μ z)
  intro i _
  apply ExtendsAtZero.sign_prod Finset.univ (f := fun j =>
    s.pairRatio.{u,v} (X (e (.inl i))) (X (e (.inr j))) ψ μ)
  exact fun j _ => s.pairRatio_order _ _ ψ μ parityMatrix (hp _) (hp _)

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter

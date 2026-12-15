import Langlands.Endoscopy.Parameter.PairwiseCancellation

/-! # Reordering and splitting the full product of pairwise modified gamma quotients -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v
variable {t : ℕ}

private theorem prod_upper {M : Type*} [CommMonoid M] (f : Fin t → Fin t → M)
    (hf : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j * f j i := by
  have he (i : Fin t) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  simp only [Finset.prod_mul_distrib, he, Finset.prod_filter]
  conv_rhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · simp [h, hf]
  · simp [h, h.not_gt]

/-- A symmetric product on unordered pairs is invariant under relabeling, even with
noninvertible factors. -/
theorem prod_Ioi_perm {M : Type*} [CommMonoid M] (f : Fin t → Fin t → M)
    (hf : ∀ i j, f i j = f j i) (e : Equiv.Perm (Fin t)) :
    (∏ i, ∏ j ∈ Finset.Ioi i, f (e i) (e j)) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  let g (i j : Fin t) := if i < j then f i j else 1
  have hg (i j : Fin t) (h : i ≠ j) : g i j * g j i = f i j := by
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [g, hl, hl.not_gt]
    · simp [g, hl, hl.not_gt, hf j i]
  have hp (a : Equiv.Perm (Fin t)) : (∏ i, ∏ j, g (a i) (a j)) =
      ∏ i, ∏ j ∈ Finset.Ioi i, f (a i) (a j) := by
    rw [prod_upper (fun i j => g (a i) (a j)) (fun i => by simp [g])]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
      hg _ _ (a.injective.ne (Finset.mem_Ioi.mp hj).ne)
  rw [← hp e]
  refine Eq.trans ?_ (hp 1)
  apply Fintype.prod_equiv e
  intro i
  exact Fintype.prod_equiv e _ _ fun j => rfl

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : QuadraticWeilLift F E) {d : Fin t → ℕ}
  (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- The product before taking the continued value at the origin. -/
def pairProduct (z : ℂ) : ℂ := ∏ i, ∏ j ∈ Finset.Ioi i, s.pairRatio.{u,v} (X i) (X j) ψ μ z

theorem pairProduct_perm (e : Equiv.Perm (Fin t)) :
    s.pairProduct.{u,v} (d := d ∘ e) (fun i => X (e i)) ψ μ = s.pairProduct.{u,v} X ψ μ := by
  funext z
  exact prod_Ioi_perm (fun i j => s.pairRatio.{u,v} (X i) (X j) ψ μ z)
    (fun i j => congrFun (s.pairRatio_comm (X i) (X j) ψ μ) z) e

theorem pairProduct_independent (r : QuadraticWeilLift F E)
    (ψ' : AdditiveCharacter F E) (μ' : HaarMeasure F E) (e : Equiv.Perm (Fin t)) :
    r.pairProduct.{u,v} (d := d ∘ e) (fun i => X (e i)) ψ' μ' = s.pairProduct.{u,v} X ψ μ := by
  rw [pairProduct_perm]
  funext z
  unfold pairProduct
  simp_rw [pairRatio_lift s _ _ _ _ r, pairRatio_auxiliary s _ _ ψ μ ψ' μ']

theorem pairProduct_last {d : Fin (t+1) → ℕ}
    (Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (z : ℂ) :
    s.pairProduct.{u,v} Y ψ μ z =
      s.pairProduct.{u,v} (d := d ∘ Fin.castSucc) (fun i => Y i.castSucc) ψ μ z *
        ∏ i : Fin t, s.pairRatio.{u,v} (Y i.castSucc) (Y (Fin.last t)) ψ μ z := by
  have he {n : ℕ} (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  unfold pairProduct
  rw [Fin.prod_univ_castSucc]
  simp only [he, Finset.prod_filter]
  have h (i : Fin t) : ¬ Fin.last t < i.castSucc := (Fin.le_last _).not_gt
  simp [h, Fin.prod_univ_castSucc, Finset.prod_mul_distrib]

theorem pairSum_last {d : Fin (t+1) → ℕ}
    (Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) :
    s.pairSum.{u,v} Y =
      s.pairSum.{u,v} (d := d ∘ Fin.castSucc) (fun i => Y i.castSucc) +
        ∑ i : Fin t, s.pairExponent.{u,v} (Y i.castSucc) (Y (Fin.last t)) := by
  have he {n : ℕ} (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  unfold pairSum
  rw [Fin.sum_univ_castSucc]
  simp only [he, Finset.sum_filter]
  have h (i : Fin t) : ¬ Fin.last t < i.castSucc := (Fin.le_last _).not_gt
  simp [h, Fin.sum_univ_castSucc, Finset.sum_add_distrib]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter

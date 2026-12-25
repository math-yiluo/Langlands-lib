import Langlands.Stabilization.Descent.ClassRegrouping

/-! # Proof of the stable class regrouping in MW VI.6.11 -/

namespace Langlands.Stabilization.Descent

open Coefficient Function

/-- For a finitely supported function on source classes that vanishes on
unmatched classes, the fibre sums have finite support and their total is the
total of the function: each matched class lies in exactly one fibre. -/
theorem ClassCorrespondence.regroup {S C A : Type*} [AddCommMonoid A]
    (p : ClassCorrespondence S C) (f : S → A) (hf : HasFiniteSupport f)
    (hzero : ∀ o, p.target o = none → f o = 0) :
    HasFiniteSupport (p.fibreSum f) ∧ (∑ᶠ c, p.fibreSum f c) = ∑ᶠ o, f o := by
  classical
  let g := fun (o : S) (c : C) => if p.target o = some c then f o else 0
  have single (o : S) : HasFiniteSupport (g o) ∧ (∑ᶠ c, g o c) = f o := by
    cases h : p.target o with
    | none =>
      simp [g, h, hzero o h, HasFiniteSupport]
    | some c =>
      have hout (d : C) (hd : d ≠ c) : g o d = 0 := by simp [g, h, Ne.symm hd]
      refine ⟨(Set.finite_singleton c).subset ?_, (finsum_eq_single _ c hout).trans ?_⟩
      · exact fun d hd => Classical.byContradiction fun hn => hd (hout d hn)
      · simp [g, h]
  have reduce : p.fibreSum f = fun c => ∑ o ∈ hf.toFinset, g o c := by
    funext c
    simp only [fibreSum, g, ← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro o ho
      exact (p.finite c).mem_toFinset.mpr (Finset.mem_filter.mp ho).2
    · intro o ho hout
      by_contra hn
      exact hout (Finset.mem_filter.mpr
        ⟨hf.mem_toFinset.mpr hn, (p.finite c).mem_toFinset.mp ho⟩)
  rw [reduce]
  refine ⟨HasFiniteSupport.sum (fun o => (single o).1) _, ?_⟩
  rw [← sum_finsum_comm _ g (fun o _ => (single o).1), finsum_eq_sum _ hf]
  exact Finset.sum_congr rfl fun o _ => (single o).2

/-- Finite support survives the weighted sum, and linear evaluation
commutes with the sum of the vector terms over each finite fibre. -/
theorem classRegrouping : ClassRegroupingStatement := by
  intro F _ _ W _ _ K C A _ _ _ S s _ p t I b hb hu hcomp
  let w := fun k x => (iLevi ((s k).D ((s k).project x)) (s k).E : ℂ)
  let i := fun k => (mwCoefficient (s k).B : ℂ)
  let f := fun k o => I (t k o)
  have hw (k : K) (x : (s k).Fixed) :
      HasFiniteSupport (fun o => w k x * b k x o) :=
    (hb k x).fun_comp (g := (w k x * ·)) (mul_zero _)
  have hf (k : K) : HasFiniteSupport (f k) := by
    have he : f k = fun o => ∑ x, w k x * b k x o := funext fun o => (hcomp k o).symm
    rw [he]
    exact HasFiniteSupport.sum (hw k) _
  have hreg (k : K) := (p k).regroup (f k) (hf k) fun o h => by simp [f, hu k o h]
  have htarget (k : K) : HasFiniteSupport (fun c => i k * (p k).fibreSum (f k) c) :=
    (hreg k).1.fun_comp (g := (i k * ·)) (mul_zero _)
  have heval : (fun c => I (weightedClassSum s p t c)) =
      fun c => ∑ k, i k * (p k).fibreSum (f k) c := by
    funext c
    simp only [weightedClassSum, ClassCorrespondence.fibreSum, map_sum, map_smul,
      smul_eq_mul, i, f]
  rw [heval]
  refine ⟨HasFiniteSupport.sum htarget _, ?_⟩
  rw [finsum_sum_comm _ (fun c k => i k * (p k).fibreSum (f k) c) (fun k _ => htarget k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_finsum, (hreg k).2]
  apply congrArg (i k * ·)
  simp_rw [mul_finsum]
  rw [sum_finsum_comm _ (fun x o => w k x * b k x o) (fun x _ => hw k x)]
  exact finsum_congr fun o => hcomp k o

end Langlands.Stabilization.Descent

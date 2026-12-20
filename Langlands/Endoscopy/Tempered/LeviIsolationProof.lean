import Langlands.Endoscopy.Tempered.LeviIsolationStatement

/-! # Linear independence on decomposable tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered

universe x v y i l

/-- Replacing every local sum by the label of a chosen member preserves a zero relation. -/
private theorem coefficient {X : Type x} [Fintype X] (D : LeviTests.{x,v,y,i} X)
    [∀ v, Nonempty (D.Y v)] (h : ∀ v, LinearIndependent ℂ (D.trace v))
    (a : X → ℂ) (ha : ∑ x, a x • D.value x = 0) (j : ∀ v, D.I v) :
    ∑ x, a x * ∏ v, D.label v (j v) x = 0 := by
  let term (s : Finset D.V) (t : ∀ v, D.Y v) (x : X) (v : D.V) :=
    if v ∈ s then D.label v (j v) x else ∑ i, D.label v i x * D.trace v i (t v)
  have aux (s : Finset D.V) (t : ∀ v, D.Y v) : ∑ x, a x * ∏ v, term s t x v = 0 := by
    induction s using Finset.induction_on generalizing t with
    | empty =>
      simpa [Finset.sum_apply, LeviTests.value, term] using congrFun ha t
    | @insert v s hv ih =>
      let b (x : X) := a x * ∏ w ∈ Finset.univ.erase v, term s t x w
      let c (i : D.I v) := ∑ x, b x * D.label v i x
      have hc : ∑ i, c i • D.trace v i = 0 := by
        funext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (ih (Function.update t v z))
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
        have he : (∏ w ∈ Finset.univ.erase v, term s (Function.update t v z) x w) =
            ∏ w ∈ Finset.univ.erase v, term s t x w := by
          refine Finset.prod_congr rfl fun w hw => ?_
          simp only [term, Function.update_of_ne (Finset.mem_erase.mp hw).1]
        rw [he, ← mul_assoc]
        change _ = b x * term s (Function.update t v z) x v
        simp [term, hv, Finset.mul_sum, mul_assoc]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
        (Fintype.linearIndependent_iff.mp (h v) c hc (j v))
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), ← mul_assoc]
      have he : (∏ w ∈ Finset.univ.erase v, term (insert v s) t x w) =
          ∏ w ∈ Finset.univ.erase v, term s t x w := by
        refine Finset.prod_congr rfl fun w hw => ?_
        simp [term, (Finset.mem_erase.mp hw).1]
      rw [he]
      change b x * term (insert v s) t x v = b x * D.label v (j v) x
      simp [term]
  simpa [term] using aux Finset.univ (fun v => Classical.arbitrary (D.Y v))

/-- Decomposable tests separate the component functions under joint label coverage
and independence of the local trace families. -/
theorem leviIsolation : LeviIsolationStatement.{x,v,y,i,l} := by
  intro X _ D _ Λ _ coord hinj hcov htrace
  refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom Λ ℂ).comp coord hinj) a
  funext ξ
  obtain ⟨j, c, hc, hj⟩ := hcov ξ
  have hz := coefficient D htrace a ha j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
  apply mul_left_cancel₀ hc
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hz
  rw [hj, mul_left_comm]

end Langlands.Endoscopy.Tempered

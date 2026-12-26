import Langlands.Endoscopy.CoTempered.StarDistributionDescent
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Descent respects relations among characters and tensors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open StarDistributionDescent
universe u v w b

private theorem descendColumns {I R : Type*} (src dst : I → R → ℂ)
    (hd : ∀ j (s : Finset I), ∃ (n : ℕ) (q : Fin n → R) (c : Fin n → ℂ),
      ∀ i ∈ s, dst i j = ∑ l, c l * src i (q l)) :
    ∃ K : Module.End ℂ (R → ℂ), ∀ i, K (src i) = dst i := by
  let f := Finsupp.linearCombination ℂ src
  let g := Finsupp.linearCombination ℂ dst
  have hk : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    rw [LinearMap.ker_rangeRestrict]
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext j
    obtain ⟨n,q,c,h⟩ := hd j x.support
    calc
      g x j = ∑ i ∈ x.support, x i * dst i j := by
        simp only [g, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
      _ = ∑ i ∈ x.support, ∑ l, c l * (x i * src i (q l)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h i hi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
      _ = ∑ l, c l * f x (q l) := by
        rw [Finset.sum_comm]
        simp only [f, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = (0 : R → ℂ) j := by simp [hx]
  obtain ⟨K,hK⟩ := ((LinearMap.liftOfSurjective f.surjective_rangeRestrict) ⟨g,hk⟩).exists_extend
  refine ⟨K, fun i => ?_⟩
  have e : ∀ x, K (f x) = g x := by
    intro x
    exact (LinearMap.congr_fun hK (f.rangeRestrict x)).trans
      (LinearMap.equivOfSurjective_apply _ _)
  simpa only [f, g, Finsupp.linearCombination_single, one_smul] using e (Finsupp.single i 1)

theorem starDistributionDescent : StarDistributionDescentStatement.{u,v,w,b} := by
  intro X Y U R _ _ _ _ F G J eval pair hd
  let E := LinearMap.pi eval
  let T := tensor pair
  let src : U ⊕ X × Y → R → ℂ := Sum.elim (fun p => E (Finsupp.single p 1))
    (fun z => T z.1 z.2)
  let dst : U ⊕ X × Y → R → ℂ := Sum.elim (fun p => E (J (Finsupp.single p 1)))
    (fun z => T (F z.1) z.2 + T z.1 (G z.2))
  obtain ⟨K,hK⟩ := descendColumns src dst (by
    intro j s
    obtain ⟨n,q,c,h₁,h₂⟩ := hd j s.toLeft s.toRight
    refine ⟨n,q,c,?_⟩
    rintro (p|z) h
    · exact h₁ p (Finset.mem_toLeft.mpr h)
    · exact h₂ z (Finset.mem_toRight.mpr h))
  refine ⟨K, ?_, fun x y => hK (.inr (x,y))⟩
  have he : K.comp E = E.comp J := by
    ext p : 2
    exact hK (.inl p)
  exact LinearMap.congr_fun he

end Langlands.Endoscopy.CoTempered

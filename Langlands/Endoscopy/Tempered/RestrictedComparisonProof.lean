import Langlands.Endoscopy.Tempered.RestrictedComparisonStatement
import Mathlib.Tactic.Choose

/-! # Extraction from the summed comparison -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered

universe x f h s u k a z

/-- For transfers chosen at every component, `Summed`, `Factors` and the linear
independence of the archimedean factors force the two finite products to agree at each
component separately. -/
private theorem isolate {X : Type x} [Fintype X] {F : Type f}
    (D : RestrictedComparison X F) (hs : D.Summed) (hf : D.Factors)
    (hi : LinearIndependent ℂ D.arch)
    (f : F) (g : ∀ x, (D.distinguished x).target)
    (hg : ∀ x, (D.distinguished x).matchesTest f (g x))
    (p : ∀ v, D.tests v) (q : ∀ v x, (D.auxiliary v x).target)
    (hq : ∀ v x, (D.auxiliary v x).matchesTest (p v) (q v x)) (x : X) :
    (D.distinguished x).stable (g x) * (∏ v, (D.auxiliary v x).stable (q v x)) =
    (D.distinguished x).op f * (∏ v, (D.auxiliary v x).op (p v)) := by
  let c (y : X) := (D.distinguished y).stable (g y) *
    (∏ v, (D.auxiliary v y).stable (q v y)) - (D.distinguished y).op f *
      (∏ v, (D.auxiliary v y).op (p v))
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp hi c ?_ x
  funext t
  obtain ⟨z, hz⟩ := hf f g hg p q hq t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hs z)
  rw [(hz y).1, (hz y).2]
  exact sub_mul _ _ _

/-- The scalar for one component is the quotient of the auxiliary operator product by the
auxiliary stable product, for fixed auxiliary tests with nonzero operator values. -/
theorem restrictedComparison : RestrictedComparisonStatement.{x,f,h,s,u,k,a,z} := by
  intro X _ F D hs hf ht hi x haux hdist
  choose p hp using haux
  choose q hq using (fun v y => ht.2 v y (p v))
  let A := ∏ v, (D.auxiliary v x).op (p v)
  let B := ∏ v, (D.auxiliary v x).stable (q v x)
  have ha : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hp v
  have hpair (f : F) (g : (D.distinguished x).target)
      (hg : (D.distinguished x).matchesTest f g) :
      (D.distinguished x).stable g * B = (D.distinguished x).op f * A := by
    choose r hr using (fun y => ht.1 y f)
    have hm (y : X) : (D.distinguished y).matchesTest f (Function.update r x g y) := by
      by_cases he : y = x
      · subst y
        simpa using hg
      · rw [Function.update_of_ne he]
        exact hr y
    simpa only [Function.update_self] using isolate D hs hf hi f _ hm p q hq x
  have hb : B ≠ 0 := by
    obtain ⟨f, hf0⟩ := hdist
    obtain ⟨g, hg⟩ := ht.1 x f
    intro hb
    apply mul_ne_zero hf0 ha
    rw [← hpair f g hg, hb, mul_zero]
  refine ⟨A / B, div_ne_zero ha hb, fun f g hg => ?_⟩
  apply mul_right_cancel₀ hb
  rw [hpair f g hg, mul_comm (A / B), mul_assoc, div_mul_cancel₀ _ hb]

end Langlands.Endoscopy.Tempered

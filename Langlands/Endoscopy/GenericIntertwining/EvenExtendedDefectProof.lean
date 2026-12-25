import Langlands.Endoscopy.GenericIntertwining.EvenExtendedDefect
import Langlands.Endoscopy.Classical.TitsEvenActionRelative

/-! # Last-axis symmetry of the type D correction -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Even.Chart

theorem evenExtendedDefect : EvenExtendedDefectStatement := by
  intro n L M N a b ha hb he
  have h₁ := ha.2.2 he
  have h₂ := hb.2.2 (ha.2.1.symm.trans he)
  have hs : (returning .even a b).image (swapLast n).act = returning .even a b := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hp,hn,hp'⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨swapLast_mem_positive hp,?_,?_⟩
      · rw [act_swapLast h₁,← map_neg]
        exact swapLast_mem_positive hn
      · rw [act_swapLast h₁,act_swapLast h₂]
        exact swapLast_mem_positive hp'
    · rw [Finset.card_image_of_injective _ (Coroot.act_injective _)]
  refine ⟨hs,fun i hi => ?_⟩
  have h : (swapLast n).act (defect .even a b) = defect .even a b := Coroot.fixed_sum hs
  have e := congrFun h i
  rw [swapLast_act,ite_eq_left hi] at e
  omega

end Langlands.Endoscopy.GenericIntertwining

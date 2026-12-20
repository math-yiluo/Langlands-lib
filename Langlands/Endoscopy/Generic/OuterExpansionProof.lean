import Langlands.Endoscopy.Generic.OuterExpansion

/-! # Preservation of the regular coefficients under averaging -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Filter
universe g i v y o k

/-- Averaging a compatible expansion preserves it, and the average over an
involution is idempotent. -/
theorem outerExpansion : OuterExpansionStatement.{g,i,v,y,o,k} := by
  intro G _ _ _ _ _ _ _ _ μ _ I _ π Y _ O _ A c τ h hτ
  obtain ⟨hc,hF,hr⟩ := hτ
  constructor
  · refine ⟨h.1,h.2.1,?_⟩
    intro a x
    filter_upwards [hc x, h.2.2 a x, h.2.2 a (τ x)] with n hn hx ht
    dsimp only [averagedExpansion, outerAverage]
    rw [map_smul, map_add, ← hn, hx, ht, hF]
    simp only [hr, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      smul_eq_mul]
    rw [show ∀ (r s t : ℂ), (2 : ℂ)⁻¹ * (r + s + (r + t)) = r + 2⁻¹ * (s + t)
      from fun r s t => by ring]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  · intro hc' f
    have hi : Hecke.TestFunction.pullback c.symm.toHomeomorph
        (Hecke.TestFunction.pullback c.symm.toHomeomorph f) = f := by
      ext x
      change f (c.symm (c.symm x)) = f x
      exact congrArg f (c.injective (by rw [c.apply_symm_apply]
                                        exact c.injective (by rw [c.apply_symm_apply, hc' x])))
    unfold outerAverage
    rw [map_smul, map_add, hi, add_comm _ f]
    module

end Langlands.Endoscopy.Generic

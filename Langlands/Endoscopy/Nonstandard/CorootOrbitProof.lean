import Langlands.Endoscopy.Nonstandard.CorootOrbit
import Langlands.Endoscopy.Nonstandard.FixedOrbitIndex
import Langlands.Endoscopy.Nonstandard.QuotientOrbitIndex

/-! # The corrected coroot orbit identity -/

namespace Langlands.Endoscopy.Nonstandard

/-- Cancelling the Levi orbits in the two fixed indices gives the inverse
relative index of the quotient lattices. -/
theorem corootOrbit {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω) : CorootOrbitStatement m := by
  classical
  have hf := fixedOrbitIndex m
  have hq := quotientOrbitIndex m
  refine ⟨hf, hq, ?_⟩
  have hL : (∏ u : m.L, m.b u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => (m.positive u).ne'
  rw [hq.2, CommonAction.coefficient, hf.1, hf.2, eq_div_iff hL, mul_comm]
  exact Fintype.prod_subtype_mul_prod_subtype (· ∈ m.L) m.b

end Langlands.Endoscopy.Nonstandard

import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient
import Langlands.Endoscopy.Nonstandard.DualCenterCoefficientProof

/-! # Comparing the dual Levi center and fixed coroot lattice coefficients -/

namespace Langlands.Endoscopy.Nonstandard.DualCenterData

/-- The Levi factors cancel from the fixed-lattice ratio, so either coefficient
can multiply the second complex scalar. -/
theorem latticeComparison.{g, i, o, bI, bX, bY, aI, aX, aY}
    {Γ : Type g} {I : Type i} {Ω : Type o} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing)
    {A : BasedDatum.{aI, aX, aY}} {B : BasedDatum.{bI, bX, bY}} {ψ : Isogeny A B}
    (ρ : CommonAction ψ Γ) (M : LeviPair ρ) : LatticeComparisonStatement D N ρ M := by
  classical
  rintro ⟨hfull, hlevi⟩
  have heq : N.coefficient = ρ.coefficient M := by
    have hL : (∏ u : D.levi, D.b u) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => (D.positive u).ne'
    rw [(coefficient D N).1, CommonAction.coefficient, hfull, hlevi, eq_div_iff hL, mul_comm]
    exact Fintype.prod_subtype_mul_prod_subtype (· ∈ D.levi) D.b
  refine ⟨heq, ?_⟩
  intro s₁ s₂
  rw [heq]

end Langlands.Endoscopy.Nonstandard.DualCenterData

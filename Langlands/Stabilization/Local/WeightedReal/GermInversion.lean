import Langlands.Stabilization.Local.WeightedReal.GermEvaluation
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Logarithmic inversion on the real Levi interval -/

noncomputable section

open Classical Langlands.GMFamily Module
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)
  (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a)

/-- The first row of the inverse in MW V.6.2(4). The split spaces are ordered
oppositely to the Levi groups. All coefficients are pulled back to `a`. -/
def inverseRow (K : Submodule ℝ E) : logFunctions R a :=
  if K = a then 1 else
    -∑ L ∈ leviSpaces R a, if _h : K < L then inverseRow L * r L K else 0
termination_by finrank ℝ E - finrank ℝ K
decreasing_by
  have hdim := Submodule.finrank_lt_finrank_of_lt _h
  have hle := Submodule.finrank_le L
  omega

/-- The sign in the expansion from the Levi with split space `L` to that with split space `K`. -/
def expansionSign (L K : Submodule ℝ E) : ℂ := (-1 : ℂ) ^ (finrank ℝ L - finrank ℝ K)

/-- The scalar multiplier of the induced orbit in MW V.6.2(5). -/
def inverseMultiplier (L : Submodule ℝ E) : logFunctions R a :=
  expansionSign a L • inverseRow R a r L

/-- A lift of the approximation tensor of one orbital generator, with induced coefficient `d`. -/
def inverseLift (L : Submodule ℝ E) {D : Type*} [AddCommGroup D] [Module ℂ D] (d : D) :
    logFunctions R a ⊗[ℂ] D := inverseMultiplier R a r L ⊗ₜ[ℂ] d

/-- The signed expansion for a single representative, in terms of the values at its inductions. -/
def signedExpansion (L : Submodule ℝ E) (v : Submodule ℝ E → ℂ) (H : regular R a) : ℂ :=
  ∑ K ∈ leviSpaces R a, if K ≤ L then expansionSign L K * (r L K).val H * v K else 0

/-- Inversion, lift evaluation and regrouping modulo weak equivalence in V.6.2(4)–(5). -/
def GermInversionStatement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  IsRootSet R → IsLeviSpace R a →
  ∀ r : Submodule ℝ E → Submodule ℝ E → logFunctions R a,
    (∀ L ∈ leviSpaces R a, r L L = 1) →
    inverseRow R a r a = 1 ∧
    (∀ K ∈ leviSpaces R a,
      (∑ L ∈ leviSpaces R a, if K ≤ L then inverseRow R a r L * r L K else 0) =
        if K = a then 1 else 0) ∧
    (∀ (L : Submodule ℝ E) (D : Type*) [AddCommGroup D] [Module ℂ D] (d : D) (H : regular R a),
      evalLift R a D H (inverseLift R a r L d) = (inverseMultiplier R a r L).val H • d) ∧
    ∀ (ι : Type*) (s : Submodule ℝ E → Finset ι)
      (F : Submodule ℝ E → ι → regular R a → ℂ) (v : Submodule ℝ E → ι → Submodule ℝ E → ℂ)
      (c : Submodule ℝ E → ℂ),
      (∀ L ∈ leviSpaces R a, ∀ i ∈ s L,
        WeaklyEquivalent R a (F L i) (signedExpansion R a r L (v L i))) →
      (∀ L ∈ leviSpaces R a, ∀ K ∈ leviSpaces R a, K ≤ L → ∑ i ∈ s L, v L i K = c K) →
      WeaklyEquivalent R a (fun H => ∑ L ∈ leviSpaces R a,
        (inverseMultiplier R a r L).val H * ∑ i ∈ s L, F L i H) (fun _ => c a)

#check GermInversionStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms

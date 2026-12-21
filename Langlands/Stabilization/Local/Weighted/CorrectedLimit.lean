import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # The corrected perturbation sum and its value at the identity -/

noncomputable section
open Classical Filter Topology Langlands.GMFamily Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)
  {F : Type*} [Field F] [TopologicalSpace F] {I : Type}

/-- The regularized sum over Levi spaces. `J t L` evaluates the equisingular integral
at the perturbation of the fixed element by `t`, with test function and measures fixed. -/
def correctedSum (r : Torus F I → Finset E → StrongDual ℝ a → ℂ)
    (J : Torus F I → Submodule ℝ E → ℂ) (t : Torus F I) : ℂ :=
  ∑ L ∈ leviSpaces R a, leviCorrection R a L (r t) * J t L

/-- The value in MW II.1.5(1) or II.1.9(4) for the corresponding family, ordinary
integrals and general-position set. Use when the indicated limit exists. -/
def correctedLimit (D : Set (Torus F I)) (r : Torus F I → Finset E → StrongDual ℝ a → ℂ)
    (J : Torus F I → Submodule ℝ E → ℂ) : ℂ :=
  limUnder (𝓝[D] 1) (correctedSum R a r J)

/-- The ordinary sum for the distribution induced to the Levi of split component `K`
in MW II.1.7(12), with coefficient `w t K L` for the further Levi `L`. -/
def inducedSum (w : Torus F I → Submodule ℝ E → Submodule ℝ E → ℂ)
    (J : Torus F I → Submodule ℝ E → ℂ) (t : Torus F I) (K : Submodule ℝ E) : ℂ :=
  ∑ L ∈ leviSpaces R a with L ≤ K, w t K L * J t L

/-- The comparison sum of MW II.1.9(5). `J₀ K` is the ordinary invariant
integral of the distribution induced to the Levi of split component `K`. -/
def inducedComparison (c : Finset E → StrongDual ℝ a → ℂ) (J₀ : Submodule ℝ E → ℂ) : ℂ :=
  ∑ K ∈ leviSpaces R a, leviCorrection R a K c * J₀ K

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.correctedLimit
#check Langlands.Stabilization.Local.Weighted.inducedSum

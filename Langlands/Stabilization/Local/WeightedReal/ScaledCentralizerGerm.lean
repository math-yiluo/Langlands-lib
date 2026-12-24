import Langlands.Stabilization.Local.WeightedReal.CentralizerGerm

/-! # Real logarithmic coefficients from the scaled pole calculation -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v w x y

/-- Every nonzero restriction to `a` of a root of `T` belongs to the
positive rational ray of an ambient root restricted to `a`. -/
def RootsOnAmbientRays {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (T : Finset E) : Prop :=
  ∀ β ∈ (restrictedRoots a T).erase 0, ∃ α ∈ (restrictedRoots a R).erase 0,
    ∃ m : ℚ, 0 < m ∧ β = (m : ℝ) • α

/-- The entries used in V.6.2(4) are the chamber values of the projected
centralizer product on each Levi interval. -/
def IsCentralizerTable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (ρ : E → E)
    (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a) : Prop :=
  ∀ L ∈ leviSpaces R a, ∀ J ∈ leviSpaces R a, J ≤ L →
    (r L J).val = centralizerLeviValue R a L J T ρ

/-- MW II.1.8(5)–(6) and II.1.9(3) in the real exponential chart of V.6.2.
The ordinary ray condition is required only at the initial Levi. -/
def ScaledCentralizerGermStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) (B : E → ℚ) (A : Submodule ℝ E)
    (b : Submodule ℝ A) (R : Finset b) (a : Submodule ℝ b) : Prop :=
  IsRootSet R → IsLeviSpace R a → (∀ α ∈ S, 0 < B α) →
  let U := (restrictedRoots b ((restrictedRoots A S).erase 0)).erase 0
  let T := (restrictedRoots b (restrictedB S B A)).erase 0
  RootsOnAmbientRays R a U →
  (∀ L : Submodule ℝ b, L ≤ a → RootsOnAmbientRays R L T) ∧
  ∀ {F : Type v} [NontriviallyNormedField F] {M : Type w} [Group M]
    {H : restrictedB S B A → Type x} [∀ β, Group (H β)]
    {V : ∀ β : restrictedB S B A, ordinaryRootsAt S B A β.val → Type y}
    [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace F (V β γ)]
    (D : ∀ β : restrictedB S B A, SplitRhoModel F M (H β) (ordinaryRootsAt S B A β.val) (V β))
    (u : M),
    (∀ β γ, ∃ t : ℝ, ((D β).tests γ).coroot = t • γ.val) →
    let ρ := scaledRho S B A D u b
    (∀ δ, ∃ s : ℝ, ρ δ = s • δ) ∧
    (∀ L ∈ leviSpaces R a, ∀ H₀ : regular R a, L.orthogonalProjectionOnto H₀.val.val ∈
      regularHeights ((restrictedRoots L T).erase 0)) ∧
    ∃ r, IsCentralizerTable R a T ρ r ∧ ∀ L ∈ leviSpaces R a, r L L = 1

#check ScaledCentralizerGermStatement

end Langlands.Stabilization.Local.WeightedReal.LogGerms

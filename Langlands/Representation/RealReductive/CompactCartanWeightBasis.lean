import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

/-! # A compact Cartan weight basis containing a prescribed vector -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {P Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
  {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
  {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}

open private exists_weightBasis_containing from Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

/-- Extend a nonzero Cartan weight vector to a basis of Cartan weight vectors. -/
theorem exists_compactCartanWeightBasis_containing {f : F}
    (hf : f ≠ 0) (hfw : f ∈ R.compactCartanWeightSpace dF η₀)
    (hspan : (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace dF η) = ⊤) :
    ∃ (ι : Type s) (b : Module.Basis ι ℂ F) (wt : ι → 𝔱 →ₗ[ℝ] ℂ) (i₀ : ι),
      b i₀ = f ∧ ∀ i, b i ∈ R.compactCartanWeightSpace dF (wt i) :=
  exists_weightBasis_containing R hf hfw hspan

end Langlands.RealReductive.RealReductiveGroup

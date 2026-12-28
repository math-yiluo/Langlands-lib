import Langlands.Endoscopy.LieKernel.Analysis

/-! # Finite sampling of orbital Fourier kernels -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Finitely many regular second arguments distinguish all linear
combinations of the kernels from a fixed transversal of regular orbits. -/
def KernelSamplingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), P.IsKernel →
    ∀ {A : Set (Space G)} (X : Orbits G A), (∀ x ∈ A, Regular G x) →
    ∃ s : Finset {z : Space G // Regular G z}, ∀ b c : Fin X.n → ℂ,
      (∀ z ∈ s, (∑ i, b i * P.iHat (X.point i) z.val) = ∑ i, c i * P.iHat (X.point i) z.val) → b = c

end Langlands.Endoscopy.Generic

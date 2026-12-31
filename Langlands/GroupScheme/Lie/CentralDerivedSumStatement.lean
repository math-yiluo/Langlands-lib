import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleProductFactors
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.KernelTargetMaps

/-! # Tangent decomposition through a simply connected derived cover -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

open scoped FieldLie

/-- The tangent maps from the full center and the individual factors of a simply
connected derived cover identify their direct sum with the ambient Lie algebra.
Distinct factors commute, and each commutes with the center. -/
def CentralDerivedSumStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K]
    {G Z D : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom Z.X.hom]
    {I : Type u} [Fintype I] (C : I → GroupScheme (Spec (CommRingCat.of K)))
    [∀ i, IsAffineHom (C i).X.hom]
    (z : Z ⟶ G) (d : D ⟶ G) (p : pi C ⟶ D),
    IsSchemeTheoreticCenter z → IsSimplyConnectedDerivedCover d p →
      let a := targetMapLinear z K
      let b := fun i => targetMapLinear (piFactorInclusionHom C i ≫ p ≫ d) K
      (∃ e : (Additive (lieKernel Z K) × (∀ i, Additive (lieKernel (C i) K))) ≃ₗ[K]
          Additive (lieKernel G K), ∀ v, e v = a v.1 + ∑ i, b i (v.2 i)) ∧
      (∀ i, Function.Injective (b i)) ∧
      (∀ i x y, ⁅b i x, a y⁆ = 0) ∧
      (∀ i j, i ≠ j → ∀ x y, ⁅b i x, b j y⁆ = 0)

end Langlands.GroupScheme.Lie

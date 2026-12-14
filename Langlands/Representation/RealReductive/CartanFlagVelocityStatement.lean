import Langlands.Representation.RealReductive.CartanRootFrameStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing

/-- An adjoint preserves the upper filtration only in a nonnegative direction.
Strictly increasing derivations annihilating the center come from positive
vectors. Fixed linear coordinates on the automorphisms have unit Jacobian
on these directions after unipotent left translation. -/
def CartanFlagVelocityStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    let L := R.complexLieAlgebra
    let w := f ∘ B.root
    let P := proj B.b (fun i => 0 < w i)
    (∀ x : L, (∀ y ∈ R.cartanRootSpace h 0, ⁅x, y⁆ ∈ Fge B.b w 0) → x ∈ Fge B.b w 0) ∧
    (∀ D : Module.End ℂ L, (∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) →
      (∀ z ∈ LieAlgebra.center ℂ L, D z = 0) → (∀ i, D (B.b i) ∈ Fgt B.b w (w i)) →
      ∃ x ∈ Fgt B.b w 0, LieAlgebra.ad ℂ L x = D) ∧
    ∃ q : Module.End ℂ L →ₗ[ℂ] L, ∀ T : Module.End ℂ L,
      (∀ i, T (B.b i) - B.b i ∈ Fgt B.b w (w i)) →
      let J := q.comp ((LinearMap.mul ℂ _ T).comp (LieAlgebra.ad ℂ L).toLinearMap)
      (∀ i, 0 < w i → J (B.b i) - B.b i ∈ Fgt B.b w (w i)) ∧
      LinearMap.det (1 + (J - 1) * P) = 1

end Langlands.RealReductive

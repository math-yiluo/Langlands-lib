import Langlands.Representation.RealReductive.CartanRootGalleryStatement

open Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h)

/-- The principal minor of `1 - T⁻¹` on the negative root indices. -/
noncomputable def flagMinor (f : Module.Dual ℝ (h →ₗ[ℝ] ℂ))
    (T : (Module.End ℂ R.complexLieAlgebra)ˣ) : ℂ :=
  coordinateMinor B.b (fun j => f (B.root j) < 0) (1 - (T⁻¹).val)

end RealReductiveGroup.CartanRootFrame

/-- Positive and negative principal minors of a triangular operator with
Cartan graded action, and their relation to the Weyl discriminant. -/
def CartanFlagDiscriminantStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Module.Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) → ∀ (W : B.Gallery f) (g : R.cartanSubgroup h)
      (T : (Module.End ℂ R.complexLieAlgebra)ˣ), IsUpper B.b (f ∘ B.root) T.val →
    gr B.b (f ∘ B.root) T.val = (R.complexAdjoint ((g : R.zeroGroup) : G) :
      Module.End ℂ R.complexLieAlgebra) →
    let χ := fun i => (R.cartanRootCharacter h (B.root (W.order i).val) g : ℂ)
    B.positiveMinor f T.val = ∏ i, χ i ∧ B.flagMinor f T = ∏ i, (1 - χ i) ∧
      ‖B.flagMinor f T‖ ^ 2 = |R.weylDiscriminant ((g : R.zeroGroup) : G)| * ‖B.positiveMinor f T.val‖

end Langlands.RealReductive

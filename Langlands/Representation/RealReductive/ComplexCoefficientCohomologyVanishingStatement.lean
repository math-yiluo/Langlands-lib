import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Vanishing of finite-coefficient cohomology for `GL_n(ℂ)` -/

noncomputable section

set_option autoImplicit false

universe w w₂

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For `GL_n(ℂ)`, relative Lie algebra cohomology with a finite-dimensional irreducible
coefficient of highest weight `wt` vanishes if the unitary irreducible representation lacks
the infinitesimal character of the negative reversed weight of `wt` in each matrix factor.
This is the matrix form of Borel–Wallach (2000), I.4.2, printed p. 15. -/
def ComplexCoefficientCohomologyVanishingStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space)
    (wt : Bool → Fin n → ℤ),
    IsIrreducibleLieRepresentation ξ → IsHarrisUnitaryHighestWeight ξ wt →
    (∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0) →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space),
    (∀ g x, U (V.action g x) = P.action g (U x)) →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
    IsHarishChandraModuleOf R V.toFrechet ρ dρ →
    (¬ HasInfinitesimalCharacterOfWeight P.lie (fun b i => -wt b i.rev)) →
    ∀ q : ℕ, Subsingleton (R.cohomologyWithCoefficients ρ dρ ρF dF q)

end Langlands.RealReductive

import Langlands.GroupScheme.Lie.VectorScheme
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # The smooth affine Lie scheme as a finite locally free vector bundle -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  [Smooth G.X.hom]

/-- Evaluation against cotangent vectors identifies them with linear functions on the
finite projective Lie module. -/
def dualLieEquiv : identityCotangent G ≃ₗ[R] Module.Dual R (Additive (lieKernel G R)) :=
  (Module.evalEquiv R (identityCotangent G)).trans (kernelFunctional G R).dualMap

/-- Linear functions on the Lie module as generators of the function algebra. -/
def dualGenerator : Module.Dual R (Additive (lieKernel G R)) →ₗ[R] functionAlgebra G :=
  (SymmetricAlgebra.ι R _).comp (dualLieEquiv G).symm.toLinearMap

/-- The affine vector bundle of the actual Lie module. The symmetric algebra
comparison is specified on every generator, including its values after extension
of scalars. The local ranks may vary with the point of the base. -/
def VectorBundleStatement : Prop :=
  ∀ {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
    [Smooth G.X.hom],
    Module.Finite R (Additive (lieKernel G R)) ∧
    Module.Projective R (Additive (lieKernel G R)) ∧
    (∀ p : PrimeSpectrum R, ∃ f : R, f ∉ p.asIdeal ∧
      Module.Free (Localization.Away f) (LocalizedModule.Away f (Additive (lieKernel G R)))) ∧
    IsSymmetricAlgebra (dualGenerator G) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A] (a : A)
      (x : Additive (lieKernel G R)) (φ : Module.Dual R (Additive (lieKernel G R))),
      evaluation G A (smoothKernelScalarExtension G A (a ⊗ₜ[R] x)) (dualGenerator G φ) =
        a * algebraMap R A (φ x)

end Langlands.GroupScheme.Lie

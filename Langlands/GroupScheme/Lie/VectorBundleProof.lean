import Langlands.GroupScheme.Lie.VectorBundle

/-! # Local freeness and dual coordinates of the smooth affine Lie scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.Lie

private theorem isSymmetricAlgebra_of_linearEquiv
    {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsSymmetricAlgebra ((SymmetricAlgebra.ι R N).comp e.toLinearMap) := by
  let f := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp e.toLinearMap)
  let g := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R M).comp e.symm.toLinearMap)
  have hfg : f.comp g = AlgHom.id R _ := by
    ext x
    simp [f, g]
  have hgf : g.comp f = AlgHom.id R _ := by
    ext x
    simp [f, g]
  exact (AlgEquiv.ofAlgHom f g hfg hgf).bijective

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  [Smooth G.X.hom]

/-- Linear functions on the Lie module freely generate the coordinate algebra. -/
theorem isSymmetricAlgebra_dualGenerator : IsSymmetricAlgebra (dualGenerator G) :=
  isSymmetricAlgebra_of_linearEquiv (dualLieEquiv G).symm

/-- The canonical presentation of the function algebra by the dual Lie module. -/
def dualSymmetricAlgebraEquiv :
    SymmetricAlgebra R (Module.Dual R (Additive (lieKernel G R))) ≃ₐ[R] functionAlgebra G :=
  (isSymmetricAlgebra_dualGenerator G).equiv

@[simp]
theorem dualSymmetricAlgebraEquiv_ι (φ : Module.Dual R (Additive (lieKernel G R))) :
    dualSymmetricAlgebraEquiv G (SymmetricAlgebra.ι R _ φ) = dualGenerator G φ :=
  SymmetricAlgebra.lift_ι_apply (dualGenerator G) φ

variable (A : Type u) [CommRing A] [Algebra R A]

omit [Smooth G.X.hom] in
attribute [local instance] coordinateOriginAlgebra in
private theorem kernelFunctional_ofId (x : Additive (lieKernel G R)) :
    kernelFunctional G A (lieKernelMapLinear G (Algebra.ofId R A) x) =
      (Algebra.linearMap R A).comp (kernelFunctional G R x) := by
  apply (identityCotangentHomEquiv G A).injective
  simp only [kernelFunctional, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Derivation.ext
  intro c
  rw [identityCotangentHomEquiv_apply, LinearMap.comp_apply]
  change kernelDerivationEquiv G (lieKernelMap G (Algebra.ofId R A) x.toMul) c =
    algebraMap R A ((identityCotangentDualEquiv G).symm (kernelDerivationLinearEquiv G x)
      (1 ⊗ₜ KaehlerDifferential.D R (coordinateAlgebra G) c))
  rw [kernelDerivationEquiv_naturality, identityCotangentDualEquiv_symm_apply]
  rfl

/-- A dual generator evaluates on a pure tensor by scalar extension of the pairing. -/
theorem evaluation_dualGenerator_tmul (a : A) (x : Additive (lieKernel G R))
    (φ : Module.Dual R (Additive (lieKernel G R))) :
    evaluation G A (smoothKernelScalarExtension G A (a ⊗ₜ[R] x)) (dualGenerator G φ) =
      a * algebraMap R A (φ x) := by
  rw [smoothKernelScalarExtension_tmul]
  change SymmetricAlgebra.lift (kernelFunctional G A
      (a • lieKernelMapLinear G (Algebra.ofId R A) x))
    (SymmetricAlgebra.ι R _ ((dualLieEquiv G).symm φ)) = _
  rw [SymmetricAlgebra.lift_ι_apply, map_smul, kernelFunctional_ofId]
  change a * algebraMap R A (dualLieEquiv G ((dualLieEquiv G).symm φ) x) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The smooth affine Lie scheme is the vector bundle of its finite projective Lie module. -/
theorem vectorBundle_spec : VectorBundleStatement.{u} := by
  intro R G _ _
  refine ⟨finite_lieKernel_of_smooth G, projective_lieKernel_of_smooth G, ?_,
    isSymmetricAlgebra_dualGenerator G, evaluation_dualGenerator_tmul G⟩
  intro p
  let L := Additive (lieKernel G R)
  have : Module.FinitePresentation R L := Module.finitePresentation_of_projective R L
  have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl L) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl L)
    (Localization.AtPrime p.asIdeal)
  exact ⟨f, hf, hfree⟩

end Langlands.GroupScheme.Lie

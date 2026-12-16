import Langlands.GroupScheme.Lie.VectorScheme

/-! # Points of the affine Lie scheme over arbitrary rings

This module proves `VectorPointsStatement` as `vectorPoints_spec`. It provides
the affineness instance `isAffineHom_vectorScheme` for the structure morphism of
`vectorScheme G`, the evaluation of `evaluation G A x` on linear generators
(`evaluation_ι`), the naturality of the kernel functional, of evaluation and of
`vectorPoints` in the test algebra (`kernelFunctional_naturality`,
`evaluation_naturality`, `vectorPoints_naturality`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

/-- The Lie scheme is the relative spectrum of an algebra, hence affine over the base. -/
instance isAffineHom_vectorScheme : IsAffineHom (vectorScheme G).hom :=
  isAffineHom_of_isAffine (Spec.map (CommRingCat.ofHom (algebraMap R (functionAlgebra G))))

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The scheme point of a tangent vector is the spectrum of its evaluation map. -/
theorem vectorPoints_apply (x : Additive (lieKernel G A)) :
    vectorPoints G A x = (algSpec R).map (CommAlgCat.ofHom (evaluation G A x)).op :=
  rfl

/-- Evaluation is the symmetric-algebra extension of the kernel functional. -/
theorem evaluation_apply (x : Additive (lieKernel G A)) :
    evaluation G A x = SymmetricAlgebra.lift (kernelFunctional G A x) :=
  rfl

/-- Evaluation on a linear generator is the kernel functional. -/
@[simp]
theorem evaluation_ι (x : Additive (lieKernel G A)) (m : identityCotangent G) :
    evaluation G A x (SymmetricAlgebra.ι R _ m) = kernelFunctional G A x m :=
  SymmetricAlgebra.lift_ι_apply _ m

/-- Epsilon scaling of the tangent vector scales evaluation on linear generators. -/
theorem evaluation_smul_ι (a : A) (x : Additive (lieKernel G A)) (m : identityCotangent G) :
    evaluation G A (a • x) (SymmetricAlgebra.ι R _ m) =
      a * evaluation G A x (SymmetricAlgebra.ι R _ m) := by
  rw [evaluation_ι, evaluation_ι, map_smul, LinearMap.smul_apply, smul_eq_mul]

attribute [local instance] coordinateOriginAlgebra

variable {A}

/-- On the class of a differential `dc`, the kernel functional is the
infinitesimal coefficient of the point's value on `c`. -/
theorem kernelFunctional_tmul_D (x : Additive (lieKernel G A)) (c : coordinateAlgebra G) :
    kernelFunctional G A x (1 ⊗ₜ KaehlerDifferential.D R (coordinateAlgebra G) c) =
      kernelDerivationEquiv G x.toMul c := by
  rw [← identityCotangentHomEquiv_apply]
  change identityCotangentHomEquiv G A
    ((identityCotangentHomEquiv G A).symm (kernelDerivationLinearEquiv G x)) c = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The kernel functional commutes with every test-algebra map. -/
theorem kernelFunctional_naturality (f : A →ₐ[R] B) (x : Additive (lieKernel G A)) :
    kernelFunctional G B (Additive.ofMul (lieKernelMap G f x.toMul)) =
      f.toLinearMap.comp (kernelFunctional G A x) := by
  apply (identityCotangentHomEquiv G B).injective
  apply Derivation.ext
  intro c
  rw [identityCotangentHomEquiv_apply, identityCotangentHomEquiv_apply,
    LinearMap.comp_apply, kernelFunctional_tmul_D, kernelFunctional_tmul_D]
  exact kernelDerivationEquiv_naturality G f x.toMul c

/-- Evaluation commutes with every test-algebra map. -/
theorem evaluation_naturality (f : A →ₐ[R] B) (x : Additive (lieKernel G A)) :
    evaluation G B (Additive.ofMul (lieKernelMap G f x.toMul)) =
      f.comp (evaluation G A x) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro m
  change evaluation G B _ (SymmetricAlgebra.ι R _ m) =
    f (evaluation G A x (SymmetricAlgebra.ι R _ m))
  rw [evaluation_ι, evaluation_ι, kernelFunctional_naturality]
  rfl

/-- The scheme point of a tangent vector is natural in the test algebra. -/
theorem vectorPoints_naturality (f : A →ₐ[R] B) (x : Additive (lieKernel G A)) :
    vectorPoints G B (Additive.ofMul (lieKernelMap G f x.toMul)) =
      (algSpec R).map (CommAlgCat.ofHom f).op ≫ vectorPoints G A x := by
  rw [vectorPoints_apply, vectorPoints_apply, evaluation_naturality]
  exact (algSpec R).map_comp (CommAlgCat.ofHom f).op (CommAlgCat.ofHom (evaluation G A x)).op

/-- The Lie scheme is affine, its points over a test algebra are the spectra of
the evaluation maps, evaluation on generators is the kernel functional and is
`A`-linear, and both kinds of evaluation are natural in the test algebra. -/
theorem vectorPoints_spec : VectorPointsStatement.{u} := by
  intro R G _
  refine ⟨inferInstance, fun A _ _ x => ⟨vectorPoints_apply G A x, evaluation_ι G A x,
    fun a m => evaluation_smul_ι G A a x m, fun B _ _ f => ⟨evaluation_naturality G f x,
      vectorPoints_naturality G f x⟩⟩⟩

end Langlands.GroupScheme.Lie

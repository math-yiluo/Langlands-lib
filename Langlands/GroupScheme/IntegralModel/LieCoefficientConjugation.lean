import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.IntegralModel.LieLatticeBaseChange
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Coefficient conjugation on integral Lie modules -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

local notation "Gₗ" => baseChanged K L G

local instance : IsAffineHom (baseChanged K L G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap K L))
  infer_instance

/-- Act on an integral Lie vector through the coefficient action on the
original group's dual-number points. -/
def coefficientConjugateLie (α : A ≃ₐ[R] A) (X : (M.baseChange A L).LieModule) : (M.baseChange A L).LieModule :=
  let e := Lie.kernelBaseChangeLinearEquiv R A M.group A
  e.symm (lieKernelMapLinear M.group α.toAlgHom (e X))

private def genericLieOriginalCoefficients :
    Additive (lieKernel Gₗ L) ≃ₗ[L] Additive (lieKernel M.group L) :=
  (Lie.kernelBaseChangeLinearEquiv K L G L).trans
    ((lieKernelLinearEquiv M.genericIso L).symm.trans
      (Lie.kernelBaseChangeLinearEquiv R K M.group L))

private theorem genericLieOriginalCoefficients_coefficientSquare
    (Z : Additive (lieKernel (M.baseChange A L).genericFibre L)) :
    genericLieOriginalCoefficients M L
      (Lie.targetMapLinear (M.baseChangeGenericIso A L).hom L Z) =
    Lie.kernelBaseChangeLinearEquiv R A M.group L
      (Lie.kernelBaseChangeLinearEquiv A L (M.baseChange A L).group L Z) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv R K M.group (DualNumber L)
    (Lie.affineBaseChangeEquiv K L G (DualNumber L)
      (Z.toMul.val ≫ (M.baseChangeGenericIso A L).hom.hom.hom) ≫
      M.genericIso.inv.hom.hom)).left =
    (Lie.affineBaseChangeEquiv R A M.group (DualNumber L)
      (Lie.affineBaseChangeEquiv A L (M.baseChange A L).group (DualNumber L) Z.toMul.val)).left
  simp only [Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc]
  rw [M.baseChangeGenericIso_hom_fst A L]
  rfl

private theorem genericLieOriginalCoefficients_lieMap (X : (M.baseChange A L).LieModule) :
    genericLieOriginalCoefficients M L (GenericLie.equiv A Gₗ ((M.baseChange A L).lieMap X)) =
    lieKernelMapLinear M.group ((Algebra.ofId A L).restrictScalars (CommRingCat.of R))
      (Lie.kernelBaseChangeLinearEquiv R A M.group A X) := by
  rw [lieMap_apply, genericLieEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change genericLieOriginalCoefficients M L
    (Lie.targetMapLinear (M.baseChangeGenericIso A L).hom L _) = _
  rw [genericLieOriginalCoefficients_coefficientSquare, LinearEquiv.apply_symm_apply]
  exact Lie.kernelBaseChangeLinearEquiv_naturality R A M.group (Algebra.ofId A L) X

private theorem genericLieOriginalCoefficients_galois (σ : L ≃ₐ[K] L)
    (X : Additive (lieKernel Gₗ L)) :
    genericLieOriginalCoefficients M L (Lie.baseChangeGaloisEquiv K L G σ X) =
    lieKernelMapLinear M.group (σ.toAlgHom.restrictScalars (CommRingCat.of R))
      (genericLieOriginalCoefficients M L X) := by
  rw [Lie.baseChangeGaloisEquiv_apply]
  simp only [genericLieOriginalCoefficients, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change Lie.kernelBaseChangeLinearEquiv R K M.group L
    (Lie.targetMapLinear M.genericIso.inv L
      (lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv K L G L X))) = _
  rw [lieKernelTargetLinear_map, Lie.kernelBaseChangeLinearEquiv_naturality]
  rfl

/-- Compatible automorphisms of the integral coefficients and the generic
field give the same conjugation after the actual generic Lie map. -/
theorem lieMap_coefficientConjugateLie (α : A ≃ₐ[R] A) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (X : (M.baseChange A L).LieModule) :
    (M.baseChange A L).lieMap (M.coefficientConjugateLie A L α X) =
      (GenericLie.equiv A Gₗ).symm (Lie.baseChangeGaloisEquiv K L G σ
        (GenericLie.equiv A Gₗ ((M.baseChange A L).lieMap X))) := by
  apply (GenericLie.equiv A Gₗ).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (genericLieOriginalCoefficients M L).injective
  rw [genericLieOriginalCoefficients_galois, genericLieOriginalCoefficients_lieMap,
    genericLieOriginalCoefficients_lieMap, coefficientConjugateLie, LinearEquiv.apply_symm_apply]
  rw [← Lie.kernelCoefficientMap_comp, ← Lie.kernelCoefficientMap_comp]
  have h :
      ((Algebra.ofId A L).restrictScalars (CommRingCat.of R)).comp α.toAlgHom =
        (σ.toAlgHom.restrictScalars (CommRingCat.of R)).comp
          ((Algebra.ofId A L).restrictScalars (CommRingCat.of R)) :=
    AlgHom.ext (fun a => DFunLike.congr_fun hσ a)
  rw [h]

end Langlands.GroupScheme.IntegralModel

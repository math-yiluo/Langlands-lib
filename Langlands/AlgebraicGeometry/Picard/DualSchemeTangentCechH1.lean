import Langlands.AlgebraicGeometry.Picard.DualSchemeTangentH1
import Langlands.AlgebraicGeometry.Picard.DualNumberDeformationModule

/-! # The chosen dual's tangent comparison on a specified affine cover -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.RigidifiedLineBundle
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.Scheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules

attribute [local instance] structureSheaf_isQuasicoherent

variable {k : Type u} [Field k] (A : AbelianScheme (Spec (CommRingCat.of k)))
  (hA : HasDualScheme A) (preservation : pullbackTensorComparisonIsIsoStatement.{u})

/-- Tensor product and epsilon scaling of the actual first-order classes correspond
to addition and scalar multiplication in the tangent space. -/
def dualTangentDeformationLinearEquiv :
    tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA) ≃ₗ[k]
      Additive (DeformationClasses preservation A.X.hom) where
  toEquiv := (dualTangentDeformationEquiv A hA preservation).trans Additive.ofMul
  map_add' := dualTangentDeformationEquiv_add A hA preservation
  map_smul' c t := by
    change Additive.ofMul (dualTangentDeformationEquiv A hA preservation (c • t)) =
      c • Additive.ofMul (dualTangentDeformationEquiv A hA preservation t)
    rw [smul_deformationClasses]
    exact congrArg Additive.ofMul
      (Subtype.ext (dualTangentDeformationEquiv_smul_val A hA preservation c t))

/-- The pullback of the chosen Poincaré family along the dual-number point of a
tangent vector, on the actual thickening of `A`. -/
def dualTangentPoincareBundle
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA)) :
    LineBundle (thickening A.X.hom) :=
  let point := rationalStalkDerivationPoint (dualScheme A hA) (dualOrigin A hA)
    (tangentSpaceAtPointDerivationEquiv (dualScheme A hA) (dualOrigin A hA) t)
  let L := (relativePullback A.X.hom (unitSection A) (unitSection_comp A) point).obj
    (poincareFamily A hA)
  (LineBundle.pullback (relativeSpaceSymmetry A.X.hom (dualNumberTest k)).inv).obj
    ((RigidifiedLineBundle.forget _).obj L)

lemma isoClass_dualTangentPoincareBundle
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA)) :
    LineBundle.isoClass preservation (dualTangentPoincareBundle A hA t) =
      (dualTangentDeformationEquiv A hA preservation t).val :=
  rfl

variable (𝒰 : A.X.left.OrderedAffineCover)

/-- The tangent map to derived structure-sheaf `H¹`, using the specified cover
to compare ordinary line-bundle deformations with cohomology. -/
def dualSchemeTangentH1Equiv :
    tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA) ≃ₗ[k]
      (DerivedSections.relativeCohomology A.X.hom 1).obj (structureSheaf A.X.left) :=
  (dualTangentDeformationLinearEquiv A hA preservation).trans
    (deformationH1LinearEquiv preservation A.X.hom 𝒰)

/-- Any normalized cocycle presentation of the pulled-back Poincaré bundle
computes the tangent class on the specified cover. -/
lemma dualSchemeTangentH1Equiv_of_cocycle
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA))
    (z : CechResolution.allPairsCocycles
      (OModulePresheaf.ofModules A.X.hom (structureSheaf A.X.left)) 𝒰)
    (e : (cocycleBundle A.X.hom 𝒰.U 𝒰.iSup_eq_top z.1 z.2).obj ≅
      (dualTangentPoincareBundle A hA t).obj) :
    dualSchemeTangentH1Equiv A hA preservation 𝒰 t =
      CechResolution.allPairsH1Map A.X.hom 𝒰 (structureSheaf A.X.left) z := by
  have h : dualTangentDeformationEquiv A hA preservation t =
      cocycleDeformationClass preservation A.X.hom 𝒰 z := by
    apply Subtype.ext
    rw [← isoClass_dualTangentPoincareBundle]
    exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ e.symm)
  change deformationH1LinearEquiv preservation A.X.hom 𝒰
      (Additive.ofMul (dualTangentDeformationEquiv A hA preservation t)) = _
  rw [h, deformationH1LinearEquiv_cocycleDeformationClass]

/-- On any normalized frames of the pulled-back Poincaré bundle, the tangent class
is represented by the first-order coefficients of the actual frame transitions. -/
lemma dualSchemeTangentH1Equiv_of_normalized_frames
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA))
    (e : (Scheme.Modules.pullback (closedPoint A.X.hom)).obj
      (dualTangentPoincareBundle A hA t).obj ≅ structureSheaf A.X.left)
    (s : ∀ i, Γ((dualTangentPoincareBundle A hA t).obj, thickenedOpens A.X.hom 𝒰.U i))
    (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (thickenedOpens A.X.hom 𝒰.U i))
    (hn : ∀ i, reducedCoefficient A.X.hom (𝒰.U i)
      (dualTangentPoincareBundle A hA t).obj e (s i) = 1) :
    dualSchemeTangentH1Equiv A hA preservation 𝒰 t =
      CechResolution.allPairsH1Map A.X.hom 𝒰 (structureSheaf A.X.left)
        ⟨frameCoefficientCochain A.X.hom 𝒰.U _ s hs,
          isCocycle_frameCoefficientCochain A.X.hom 𝒰.U _ e s hs hn⟩ :=
  dualSchemeTangentH1Equiv_of_cocycle A hA preservation 𝒰 t _
    (normalizedFrameIso A.X.hom 𝒰.U _ e s hs hn 𝒰.iSup_eq_top).symm

end Langlands.AbelianScheme

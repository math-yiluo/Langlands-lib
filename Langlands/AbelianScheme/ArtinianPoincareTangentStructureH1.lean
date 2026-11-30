import Langlands.AbelianScheme.ArtinianHodgeAllPairs
import Langlands.AlgebraicGeometry.Picard.DualSchemeTangentCechH1

/-! # The dual tangent comparison in the degree-one Hodge sequence -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.AlgebraicGeometry.Modules
open Langlands.Scheme Langlands.Scheme.Modules

variable {k : Type u} [Field k] (A : AbelianScheme (Spec (CommRingCat.of k)))
  (hA : HasDualScheme A) (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]

/-- The tangent space of the chosen dual identifies with the function quotient
of degree-one de Rham cohomology on the supplied finite affine cover. -/
def dualTangentStructureH1Equiv :
    tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA) ≃ₗ[k] structureH1 A.X.hom U :=
  (dualSchemeTangentH1Equiv A hA preservation (orderedCoverOfAffineCover U)).trans
    (structureH1Equiv A.X.hom U).symm

/-- A normalized cocycle bundle isomorphic to the tangent Poincaré pullback
represents the class of the tangent vector in the function quotient. -/
theorem dualTangentStructureH1Equiv_of_cocycle
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA))
    (z : CechResolution.allPairsCocycles (OModulePresheaf.ofModules A.X.hom (structureSheaf A.X.left))
      (orderedCoverOfAffineCover U))
    (e : (cocycleBundle A.X.hom (coverOpens U) U.openCover.iSup_opensRange z.1 z.2).obj ≅
      (dualTangentPoincareBundle A hA t).obj) :
    dualTangentStructureH1Equiv A hA preservation U t =
      (structureBoundaries A.X.hom U).mkQ (structureCocycleOfAllPairs A.X.hom U z) := by
  let V := orderedCoverOfAffineCover U
  let c := structureCocycleOfAllPairs A.X.hom U z
  apply (structureH1Equiv A.X.hom U).injective
  have h := dualSchemeTangentH1Equiv_of_cocycle A hA preservation V t z e
  have hc := (functionCocycleClass_structureCocycleOfAllPairs A.X.hom U z).symm
  have hq := (structureH1Equiv_mkQ A.X.hom U c).symm
  exact ((structureH1Equiv A.X.hom U).apply_symm_apply
    (dualSchemeTangentH1Equiv A hA preservation V t)).trans (h.trans (hc.trans hq))

/-- The explicit function quotient receives the class of the epsilon coefficients
of the actual normalized transitions in the tangent pullback of the Poincaré bundle. -/
theorem dualTangentStructureH1Equiv_of_normalized_frames
    (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA))
    (e : (Scheme.Modules.pullback (closedPoint A.X.hom)).obj
      (dualTangentPoincareBundle A hA t).obj ≅ structureSheaf A.X.left)
    (s : ∀ i : U.I₀, Γ((dualTangentPoincareBundle A hA t).obj,
      thickenedOpens A.X.hom (coverOpens U) i))
    (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (thickenedOpens A.X.hom (coverOpens U) i))
    (hn : ∀ i, reducedCoefficient A.X.hom (coverOpens U i)
      (dualTangentPoincareBundle A hA t).obj e (s i) = 1) :
    dualTangentStructureH1Equiv A hA preservation U t =
      (structureBoundaries A.X.hom U).mkQ
        (structureCocycleOfAllPairs A.X.hom U
          ⟨frameCoefficientCochain A.X.hom (coverOpens U) _ s hs,
            isCocycle_frameCoefficientCochain A.X.hom (coverOpens U) _ e s hs hn⟩) := by
  exact dualTangentStructureH1Equiv_of_cocycle A hA preservation U t _
    (normalizedFrameIso A.X.hom (coverOpens U) _ e s hs hn U.openCover.iSup_opensRange).symm

end Langlands.AbelianScheme

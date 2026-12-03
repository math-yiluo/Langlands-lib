import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriConnectedImageStatement
import Langlands.BruhatTits.IntegralModels.ConnectedImage.WeilModel
import Langlands.BruhatTits.IntegralModels.ConnectedImage.SplitNorm
import Langlands.GroupScheme.Torus.WeilRestrictionGeometricallyConnected

/-! # Proof: the torus Iwahori subgroup is the image of a connected smooth model

Let `K = inertiaFixedField F`, `O = fixedFieldIntegers F`, and let `L / K` be a finite Galois
intermediate field of `F^sep / K` splitting the torus `T`, with `σ : T_L ≅ 𝔾ₘ^I`. Write `O_L`
for the valuation ring of `L`. The source group is `S = Res_{(I → L)/K} 𝔾ₘ`, its model is
`Res_{(I → O_L)/O} 𝔾ₘ`, and the homomorphism `S ⟶ T` is the composite of the map
`S ⟶ Res_{L/K} T_L` given by the split coordinates with the algebraic norm. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building

namespace Langlands.BruhatTits.IntegralModels

attribute [local instance 1500] Algebra.toModule Module.Projective.of_free Module.Free.of_divisionRing
attribute [local instance high] Function.algebra Pi.Function.module
  IntermediateField.instAlgebraSubtypeMem_1 IntermediateField.instModuleSubtypeMem_1
  ValuationSubring.instAlgebraSubtypeMem Valuation.HasExtension.instAlgebra_valuationSubring

namespace ConnectedImage

section Points

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
  (I : Type u) [Fintype I] [DecidableEq I]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
  [IsAffine (baseChanged (inertiaFixedField F) L T.toGrp).X.left]
  [LocallyOfFiniteType (baseChanged (inertiaFixedField F) L T.toGrp).X.hom]
  (σ : baseChanged (inertiaFixedField F) L T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)

omit [IsAffine T.X.left] [IsAffine (baseChanged (inertiaFixedField F) L T.toGrp).X.left]
  [LocallyOfFiniteType (baseChanged (inertiaFixedField F) L T.toGrp).X.hom] in
/-- The image of the integral points under `splitPoint` is the character-valuation kernel. -/
theorem mem_characterValuationKernel_iff_exists (x : rationalPoints
    (baseChanged (inertiaFixedField F) L T.toGrp)) :
    x ∈ characterValuationKernel (intermediateValuation F L)
        (baseChanged (inertiaFixedField F) L T.toGrp) ↔
      ∃ y ∈ (model F L I).integralPoints, splitPoint F L I T σ y = x :=
  mem_characterValuationKernel_iff_exists_of_splitPoint F L I T σ
    (intermediateValuation F L) (fun y => y ∈ (model F L I).integralPoints)
    (mem_model_integralPoints_iff F L I) x

/-- The image of the integral points of the model is the torus Iwahori subgroup. -/
theorem map_model_integralPoints :
    (model F L I).integralPoints.map (rationalPoints.map (normMap F L I T σ)) =
      torusNormIwahori (inertiaFixedField F) L (intermediateValuation F L) T := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨splitPoint F L I T σ y,
      (mem_characterValuationKernel_iff_exists F L I T σ _).mpr ⟨y, hy, rfl⟩,
      (map_normMap F L I T σ y).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (mem_characterValuationKernel_iff_exists F L I T σ x).mp hx
    exact ⟨y, hy, (map_normMap F L I T σ y).trans
      (congrArg (rationalNorm (inertiaFixedField F) L T) hxy)⟩

end Points

end ConnectedImage

open ConnectedImage in
/-- **KP Lemma B.3.1 and Definition 2.5.13.** The torus Iwahori subgroup `T(K)^0` is the image
of the integral points of the smooth model `Res_{(I → O_L)/O} 𝔾ₘ`, which has geometrically
connected fibres, under split coordinates followed by the norm. -/
theorem unramifiedTorusIwahoriConnectedImage :
    UnramifiedTorusIwahoriConnectedImageStatement.{u} := by
  intro F _ _ _ _ T _ L _ _ hsplit
  classical
  obtain ⟨I, hI, ⟨σ⟩⟩ := hsplit
  let : Fintype I := Fintype.ofFinite I
  have hT : IsSplitTorus (baseChanged (inertiaFixedField F) L T.toGrp) := ⟨I, hI, ⟨σ⟩⟩
  have : IsAffineHom (baseChanged (inertiaFixedField F) L T.toGrp).X.hom := hT.isAffineHom
  have : IsAffine (baseChanged (inertiaFixedField F) L T.toGrp).X.left :=
    isAffine_of_isAffineHom (baseChanged (inertiaFixedField F) L T.toGrp).X.hom
  have := hT.smooth
  let := piIntegersProjective F L I
  refine ⟨WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L), model F L I,
    normMap F L I T σ, ?_, ?_, map_model_integralPoints F L I T σ⟩
  · exact WeilGm.integralModel_isSmooth (fixedFieldIntegers F) (inertiaFixedField F)
      (I → integers F L) (I → L) (piTensorEquiv F L I)
  · exact WeilGm.geometricallyConnected (fixedFieldIntegers F) (I → integers F L)

end Langlands.BruhatTits.IntegralModels

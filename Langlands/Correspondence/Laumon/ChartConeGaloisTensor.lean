import Langlands.Correspondence.Laumon.ChartConeTensorExchange
import Langlands.Correspondence.Laumon.DerivedPullbackCompTensor
import Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining

/-!
# Exchange of tensor comparisons with the composition isomorphisms of pullbacks
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone Langlands.DerivedTensorCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance 50000] derivedTensorMonoidalUpperStar

section TwoSquares

variable {T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} (i₁ : S₁ ⟶ T₁) (j₁ : G₁ ⟶ T₁) (i₂ : S₂ ⟶ T₂)
  (j₂ : G₂ ⟶ T₂) {fT : T₂ ⟶ T₁} {fS : S₂ ⟶ S₁} {fG : G₂ ⟶ G₁} [WeaklyEtale fT]
  (sqi : CommSq i₂ fS fT i₁) (sqj : CommSq fG j₂ j₁ fT)
  {Xb : Scheme.{u}} {π₁ : T₁ ⟶ Xb} {π₂ : T₂ ⟶ Xb} (hπ : fT ≫ π₁ = π₂)

set_option maxHeartbeats 1000000 in
/-- **Exchange of the tensor comparisons over a base.** For pullbacks `K = Lπ₁^* B`, `W = Lπ₁^* W'`
of complexes on a base along `π₁`, and a factorization `fT ≫ π₁ = π₂`, the exchange
`genMapExchange` of the cone triangles of `genUnit` along a morphism of specialization squares,
followed by the cone map of the composition isomorphism `Lf_T^* Lπ₁^* B ⟶ Lπ₂^* B`, tensored with
the pullback comparison followed by `Li₂^*` of the composition isomorphism for `W'`, is carried by
the tensor comparisons `unitConeTensorHom` to the exchange at `K ⊗ W` followed by the cone map of
the inverse tensorator of `Lf_T^*` and the tensor product of the composition isomorphisms. -/
theorem genMapExchange_compOfEq_tensor_hom₃
    (B W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Xb) Ab.{u + 1})
      (condensedRingObj Λ Xb))) :
    (Functor.Monoidal.μIso L((fS)^*⟦Λ⟧)
        ((derivedConeTriangle (genUnit Λ i₁ j₁)).obj (L((π₁)^*⟦Λ⟧).obj B)).obj₃
        (L((i₁)^*⟦Λ⟧).obj (L((π₁)^*⟦Λ⟧).obj W))).inv ≫
      ((((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧)
            ((fS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi).hom
            (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁)
              (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
              (upperStarSquareComparison Λ sqj))
            (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app
            (L((π₁)^*⟦Λ⟧).obj B)).hom₃ ≫
          ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
            ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B)).hom₃) ⊗ₘ
        ((pullbackSquareComparison Λ sqi).hom.app (L((π₁)^*⟦Λ⟧).obj W) ≫
          L((i₂)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app W))) ≫
      (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j₂)
        (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).app (L((π₂)^*⟦Λ⟧).obj B)).app
          (L((π₂)^*⟦Λ⟧).obj W)).hom₃ =
    L((fS)^*⟦Λ⟧).map (((unitConeTensorHom (upperStarLowerStarAdjunction Λ j₁)
        (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).app (L((π₁)^*⟦Λ⟧).obj B)).app
          (L((π₁)^*⟦Λ⟧).obj W)).hom₃ ≫
      ((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧)
            ((fS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi).hom
            (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁)
              (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
              (upperStarSquareComparison Λ sqj))
            (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app
          (L((π₁)^*⟦Λ⟧).obj B ⊗ L((π₁)^*⟦Λ⟧).obj W)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        ((Functor.Monoidal.μIso L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B)
            (L((π₁)^*⟦Λ⟧).obj W)).inv ≫
          ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B ⊗ₘ
            (leftDerivedUpperStarCompOfEq Λ hπ).inv.app W))).hom₃ := by
  have E := genMapExchange_tensor_hom₃_unfolded Λ i₁ j₁ i₂ j₂ sqi sqj
    (L((π₁)^*⟦Λ⟧).obj B) (L((π₁)^*⟦Λ⟧).obj W)
  have hN := tensorComparison_hom₃_naturality
    (unitConeTensorHom (upperStarLowerStarAdjunction Λ j₂)
      (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit))
    ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app W)
  have hm : ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        (Functor.LaxMonoidal.μ L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B) (L((π₁)^*⟦Λ⟧).obj W))).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        (Functor.OplaxMonoidal.δ L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B)
          (L((π₁)^*⟦Λ⟧).obj W))).hom₃ = 𝟙 _ := by
    rw [← Pretriangulated.comp_hom₃, ← Functor.map_comp, Functor.Monoidal.μ_δ,
      CategoryTheory.Functor.map_id]
    rfl
  have hy : ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        ((Functor.Monoidal.μIso L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B)
            (L((π₁)^*⟦Λ⟧).obj W)).inv ≫
          ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B ⊗ₘ
            (leftDerivedUpperStarCompOfEq Λ hπ).inv.app W))).hom₃ =
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        (Functor.OplaxMonoidal.δ L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B)
          (L((π₁)^*⟦Λ⟧).obj W))).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B ⊗ₘ
          (leftDerivedUpperStarCompOfEq Λ hπ).inv.app W)).hom₃ := by
    rw [Functor.map_comp, Pretriangulated.comp_hom₃]
    rfl
  refine inv_comp_tensorHom_comp_eq_of_exchange (μ := Functor.Monoidal.μIso L((fS)^*⟦Λ⟧)
    ((derivedConeTriangle (genUnit Λ i₁ j₁)).obj (L((π₁)^*⟦Λ⟧).obj B)).obj₃
    (L((i₁)^*⟦Λ⟧).obj (L((π₁)^*⟦Λ⟧).obj W))) E hm hN hy

set_option maxHeartbeats 1000000 in
/-- **Exchange along the tensorator of a pullback over a base.** For `B`, `W'` on a base and a
factorization `fT ≫ π₁ = π₂`, the exchange `genMapExchange` at `Lπ₁^* B ⊗ Lπ₁^* W'`, followed by
the cone map of the inverse tensorator of `Lf_T^*` and the tensor product of the composition
isomorphisms, is compatible with the cone maps of the inverse tensorators of `Lπ₁^*` and `Lπ₂^*`
and with the exchange at `Lπ₁^*(B ⊗ W')` followed by the cone map of the composition
isomorphism. -/
theorem genMapExchange_compOfEq_map_hom₃
    (B W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Xb) Ab.{u + 1})
      (condensedRingObj Λ Xb))) :
    L((fS)^*⟦Λ⟧).map ((derivedConeTriangle (genUnit Λ i₁ j₁)).map
        (Functor.Monoidal.μIso L((π₁)^*⟦Λ⟧) B W).inv).hom₃ ≫
      (((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧)
            ((fS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi).hom
            (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁)
              (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
              (upperStarSquareComparison Λ sqj))
            (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app
          (L((π₁)^*⟦Λ⟧).obj B ⊗ L((π₁)^*⟦Λ⟧).obj W)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
          ((Functor.Monoidal.μIso L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B)
              (L((π₁)^*⟦Λ⟧).obj W)).inv ≫
            ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B ⊗ₘ
              (leftDerivedUpperStarCompOfEq Λ hπ).inv.app W))).hom₃) =
    (((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧)
            ((fS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi).hom
            (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁)
              (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
              (upperStarSquareComparison Λ sqj))
            (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).app
          (L((π₁)^*⟦Λ⟧).obj (B ⊗ W))).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
          ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app (B ⊗ W))).hom₃) ≫
      ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
        (Functor.Monoidal.μIso L((π₂)^*⟦Λ⟧) B W).inv).hom₃ := by
  have h₁ := congrArg TriangleMorphism.hom₃
    ((derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧)
      ((fS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi).hom
      (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁)
        (upperStarLowerStarAdjunction Λ j₂) (upperStarSquareComparison Λ sqi).hom
        (upperStarSquareComparison Λ sqj))
      (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)).naturality
      (Functor.Monoidal.μIso L((π₁)^*⟦Λ⟧) B W).inv)
  rw [Pretriangulated.comp_hom₃, Pretriangulated.comp_hom₃] at h₁
  have M' : L((fT)^*⟦Λ⟧).map (Functor.Monoidal.μIso L((π₁)^*⟦Λ⟧) B W).inv ≫
      (Functor.Monoidal.μIso L((fT)^*⟦Λ⟧) (L((π₁)^*⟦Λ⟧).obj B) (L((π₁)^*⟦Λ⟧).obj W)).inv ≫
        ((leftDerivedUpperStarCompOfEq Λ hπ).inv.app B ⊗ₘ
          (leftDerivedUpperStarCompOfEq Λ hπ).inv.app W) =
      (leftDerivedUpperStarCompOfEq Λ hπ).inv.app (B ⊗ W) ≫
        (Functor.Monoidal.μIso L((π₂)^*⟦Λ⟧) B W).inv :=
    inv_comp_inv_comp_eq_comp_inv
      (μ₂ := L((fT)^*⟦Λ⟧).mapIso (Functor.Monoidal.μIso L((π₁)^*⟦Λ⟧) B W))
      (leftDerivedUpperStarCompOfEq_inv_app_tensor Λ hπ B W)
  have h₂ := map_hom₃_comp_map_hom₃_eq (derivedConeTriangle (genUnit Λ i₂ j₂)) M'
  hkapply @comp_comp_eq_comp_comp_of_eq_of_eq using h₁, h₂

end TwoSquares

end Langlands.Henniart.Laumon

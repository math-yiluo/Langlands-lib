import Langlands.Correspondence.Laumon.ChartPullbackConeExchange
import Langlands.Correspondence.Laumon.ChartConeMapExchange
import Langlands.CategoryTheory.DerivedConeExchangePasting

/-!
# Composition law of the pullback exchanges of specialization cone triangles

The pullback exchange `chartPullbackConeExchange` of the cone triangles of the specialization
units along a composite morphism of specialization squares is the composite of the exchanges,
through the composition isomorphisms of the derived pullbacks. No étaleness is needed: the
exchanges are computed through the computation units of the derived pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {T₀ S₀ G₀ T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} {i₀ : S₀ ⟶ T₀} {j₀ : G₀ ⟶ T₀}
  {i₁ : S₁ ⟶ T₁} {j₁ : G₁ ⟶ T₁} {i₂ : S₂ ⟶ T₂} {j₂ : G₂ ⟶ T₂}
  {hT : T₁ ⟶ T₀} {hS : S₁ ⟶ S₀} {hG : G₁ ⟶ G₀} {kT : T₂ ⟶ T₁} {kS : S₂ ⟶ S₁} {kG : G₂ ⟶ G₁}
  {lT : T₂ ⟶ T₀} {lS : S₂ ⟶ S₀} {lG : G₂ ⟶ G₀}
  (sqhi : CommSq i₁ hS hT i₀) (sqhj : CommSq hG j₁ j₀ hT)
  (sqki : CommSq i₂ kS kT i₁) (sqkj : CommSq kG j₂ j₁ kT)
  (sqli : CommSq i₂ lS lT i₀) (sqlj : CommSq lG j₂ j₀ lT)

set_option maxHeartbeats 1000000 in
/-- **Composition law of the pullback exchanges of the specialization cone triangles**, third
component: for `kT ≫ hT = lT`, `kS ≫ hS = lS` and `kG ≫ hG = lG`, the exchange along the
composite is the composite of the exchanges, through the composition isomorphisms of the derived
pullbacks. -/
theorem chartPullbackConeExchange_comp_hom₃ (eT : kT ≫ hT = lT) (eS : kS ≫ hS = lS)
    (eG : kG ≫ hG = lG)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀))) :
    ((chartPullbackConeExchange Λ sqli sqlj).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
          ((leftDerivedUpperStarCompOfEq Λ eT).hom.app K)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj K).obj₃ ≫
        L((kS)^*⟦Λ⟧).map ((chartPullbackConeExchange Λ sqhi sqhj).app K).hom₃ ≫
        ((chartPullbackConeExchange Λ sqki sqkj).app (L((hT)^*⟦Λ⟧).obj K)).hom₃ := by
  subst eT eS eG
  have ha := upperStarSquareComparison_paste_vert₂ Λ i₀ i₁ i₂ sqhi sqki sqli
  have hc : ∀ M, (upperStarSquareComparison Λ sqlj).hom.app M ≫
      (upperStarComp Λ kG hG).hom.app ((j₀)^*⟦Λ⟧.obj M) =
      (j₂)^*⟦Λ⟧.map ((upperStarComp Λ kT hT).hom.app M) ≫
        (upperStarSquareComparison Λ sqkj).hom.app ((hT)^*⟦Λ⟧.obj M) ≫
        (kG)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqhj).hom.app M) :=
    fun M => (upperStarSquareComparison_paste Λ sqhj sqkj sqlj M).symm
  have hb := unitExchangeSnd_paste_along (upperStarLowerStarAdjunction Λ j₀)
    (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
    (upperStarSquareComparison Λ sqki).hom (upperStarSquareComparison Λ sqhi).hom
    (upperStarSquareComparison Λ sqli).hom (upperStarSquareComparison Λ sqkj)
    (upperStarSquareComparison Λ sqhj) (upperStarSquareComparison Λ sqlj)
    (upperStarComp Λ kT hT).hom (upperStarComp Λ kS hS).hom (upperStarComp Λ kG hG).hom
    ha hc
  exact derivedConeTriangleExchangeWithUnit_comp_hom₃ (genUnit Λ i₀ j₀) (genUnit Λ i₁ j₁)
    (genUnit Λ i₂ j₂)
    ((hT)^*⟦Λ⟧) ((hS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqhi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
      (upperStarSquareComparison Λ sqhi).hom (upperStarSquareComparison Λ sqhj))
    (unitExchange_comm _ _ _ _)
    ((kT)^*⟦Λ⟧) ((kS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqki).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqki).hom (upperStarSquareComparison Λ sqkj))
    (unitExchange_comm _ _ _ _)
    ((kT ≫ hT)^*⟦Λ⟧) ((kS ≫ hS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqli).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqli).hom (upperStarSquareComparison Λ sqlj))
    (unitExchange_comm _ _ _ _)
    (upperStarComp Λ kT hT).hom (upperStarComp Λ kS hS).hom
    (upperStarQIso Λ hT) (upperStarQIso Λ hS) (upperStarQIso Λ kT) (upperStarQIso Λ kS)
    (upperStarQIso Λ (kT ≫ hT)) (upperStarQIso Λ (kS ≫ hS))
    (leftDerivedUpperStarComp Λ kT hT).hom (leftDerivedUpperStarComp Λ kS hS).hom
    ha hb
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ kT hT K)
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ kS hS K) K

end Langlands.Henniart.Laumon

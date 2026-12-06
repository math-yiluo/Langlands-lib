import Langlands.Correspondence.Laumon.ChartConeAction
import Langlands.CategoryTheory.DerivedMateComputation
import Langlands.CategoryTheory.DerivedFactorRealizationTwo

/-!
# Pullback of specialization cone triangles

The underived square for specialization comes from the two pullback comparisons and the
mate of the generic comparison. Applying this square to cochain mapping cones and passing
to the derived category gives the pullback exchange of specialization triangles.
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
  {T₁ T₂ S₁ S₂ G₁ G₂ : Scheme.{u}} {c : T₁ ⟶ T₂} {s : S₁ ⟶ S₂} {g : G₁ ⟶ G₂}
  {i₁ : S₁ ⟶ T₁} {i₂ : S₂ ⟶ T₂} {j₁ : G₁ ⟶ T₁} {j₂ : G₂ ⟶ T₂}
  (si : CommSq i₁ s c i₂) (sj : CommSq g j₁ j₂ c)

/-- The pullback exchange for cone triangles of the two specialization units. On complexes it
uses the square of the underived units and the additive pullback of a mapping cone. -/
def chartPullbackConeExchange :
    derivedConeTriangle (genUnit Λ i₂ j₂) ⋙ L((s)^*⟦Λ⟧).mapTriangle ⟶
      L((c)^*⟦Λ⟧) ⋙ derivedConeTriangle (genUnit Λ i₁ j₁) :=
  derivedConeTriangleExchangeWithUnit (genUnit Λ i₂ j₂) (genUnit Λ i₁ j₁)
    ((c)^*⟦Λ⟧) ((s)^*⟦Λ⟧) (upperStarSquareComparison Λ si).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₂) (upperStarLowerStarAdjunction Λ j₁)
      (upperStarSquareComparison Λ si).hom (upperStarSquareComparison Λ sj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ c) (upperStarQIso Λ s)

/-- The first vertex of the cone exchange is the pullback comparison on the special fibres. -/
theorem chartPullbackConeExchange_hom₁
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T₂) Ab.{u + 1})
      (condensedRingObj Λ T₂))) :
    L((s)^*⟦Λ⟧).map ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₂)
        (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((chartPullbackConeExchange Λ si sj).app K).hom₁ ≫
        (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₁)
          (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((c)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ si).hom.app K :=
  unitConeExchangeWithUnit_hom₁ (upperStarLowerStarAdjunction Λ j₂)
    (upperStarLowerStarAdjunction Λ j₁)
    (upperStarSquareComparison Λ si).hom _ (unitExchange_comm _ _ _ _)
    (upperStarQIso Λ c) (upperStarQIso Λ s) _ _ _
    (fstRealization_of_factorIso₂ (upperStarComp Λ s i₂) (upperStarComp Λ i₁ c)
      (by rw [si.w]) (pullbackSquareComparison Λ si).hom rfl
      (upperStarSquareComparison Λ si).hom rfl) K

section SecondVertex

variable [WeaklyEtale j₁] [WeaklyEtale j₂]

set_option maxHeartbeats 1000000 in
/-- The second vertex is the derived exchange of the targets of the specialization units. -/
theorem chartPullbackConeExchange_hom₂
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T₂) Ab.{u + 1})
      (condensedRingObj Λ T₂))) :
    L((s)^*⟦Λ⟧).map ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₂)
        (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((chartPullbackConeExchange Λ si sj).app K).hom₂ ≫
        (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₁)
          (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((c)^*⟦Λ⟧).obj K) =
      (derivedUnitExchangeSnd (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
        (pullbackSquareComparison Λ si).hom (pullbackSquareComparison Λ sj)).app K := by
  have hj' : FstRealization (upperStarSquareComparison Λ sj).inv
      (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (upperStarQIso Λ c) (upperStarQIso Λ g) (pullbackSquareComparison Λ sj).inv := by
    have hflip := congrArg Iso.hom (pullbackSquareComparison_flip Λ sj)
    rw [Iso.symm_hom] at hflip
    rw [← upperStarSquareComparison_flip_hom Λ sj, ← hflip]
    exact fstRealization_of_factorIso₂ (upperStarComp Λ g j₂) (upperStarComp Λ j₁ c)
      (by rw [sj.w]) (pullbackSquareComparison Λ sj.flip).hom rfl
      (upperStarSquareComparison Λ sj.flip).hom rfl
  have h := computesExchange_derivedUnitExchangeSnd (upperStarLowerStarAdjunction Λ j₂)
    (upperStarLowerStarAdjunction Λ j₁)
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
    (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ c) (upperStarQIso Λ g) (upperStarQIso Λ s)
    (upperStarSquareComparison Λ si).hom (pullbackSquareComparison Λ si).hom
    (upperStarSquareComparison Λ sj) (pullbackSquareComparison Λ sj)
    (fstRealization_of_factorIso₂ (upperStarComp Λ s i₂) (upperStarComp Λ i₁ c)
      (by rw [si.w]) (pullbackSquareComparison Λ si).hom rfl
      (upperStarSquareComparison Λ si).hom rfl)
    (jRealization_of_factorIso₂ (upperStarComp Λ j₁ c) (upperStarComp Λ g j₂)
      (by rw [sj.w]) (pullbackSquareComparison Λ sj).hom rfl
      (upperStarSquareComparison Λ sj).hom rfl)
    hj'
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
  exact unitConeExchangeWithUnit_hom₂ (upperStarLowerStarAdjunction Λ j₂)
    (upperStarLowerStarAdjunction Λ j₁)
    (upperStarSquareComparison Λ si).hom _ (unitExchange_comm _ _ _ _)
    (upperStarQIso Λ c) (upperStarQIso Λ s)
    (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    _ h K

end SecondVertex

/-- For an automorphism of the two fibres of one chart, the exchange via computation units
agrees with the exchange on K-injective representatives. -/
theorem chartPullbackConeExchange_eq_genExchange
    {T S G : Scheme.{u}} {i : S ⟶ T} {j : G ⟶ T} {c : T ⟶ T} {s : S ⟶ S} {g : G ⟶ G}
    [IsIso c] (si : CommSq i s c i) (sj : CommSq g j j c) :
    chartPullbackConeExchange Λ si sj = genExchange Λ i j si sj :=
  derivedConeTriangleExchangeWithUnit_eq (genUnit Λ i j) (genUnit Λ i j)
    ((c)^*⟦Λ⟧) ((s)^*⟦Λ⟧) (upperStarSquareComparison Λ si).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
      (upperStarSquareComparison Λ si).hom (upperStarSquareComparison Λ sj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ c) (upperStarQIso Λ s)

end Langlands.Henniart.Laumon

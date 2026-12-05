import Langlands.Correspondence.Laumon.ChartVanishingShiftStatement
import Langlands.CategoryTheory.FunctorialConeShift
import Langlands.CategoryTheory.DerivedUnitConeShift
import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreTriangle

/-!
# Shift comparison of the chosen vanishing cycles compatible with the arithmetic action

This file proves `ChartVanishingShiftStatement` (module
`Langlands.Correspondence.Laumon.ChartVanishingShiftStatement`) as `chartVanishingShift`.

The cone triangles of specialization `chartConeTriangle Λ f` are the derived cone triangles of the
whiskered unit of `Lj^* ⊣ Rj_*`, so they carry the shift isomorphism
`chartConeTriangleShiftIso` (from `Langlands.DerivedCone.derivedConeTriangleShiftIso`). The
comparison `θ = chartVanishingShiftMap` is its third component, conjugated by the comparison
isomorphisms of the functorial specialization cone (`FunctorialCone.shiftTransport`).

* For even `n`, its first two components are the shift compatibilities of `Li^*` and of the
  nearby cycles (`chartConeTriangleShiftIso_hom₁`, `chartConeTriangleShiftIso_hom₂`), so `θ`
  satisfies `IsChartVanishingShift` (`isChartVanishingShift_chartVanishingShiftMap`).
* The shift isomorphism is compatible with the exchange `chartExchange` along the arithmetic
  automorphism of the chart (`Langlands.DerivedCone.derivedConeTriangleExchange_shift_hom₃`), and
  the composition isomorphism of the pullbacks along `strictChartGalois ≫ strictChartProjection =
  strictChartProjection` commutes with the shifts; `FunctorialCone.shiftTransport_action` turns
  these into the intertwining identity (`chartVanishingShiftMap_action`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

open Langlands.DerivedCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The shift isomorphism `T(K[n]) ≅ T(K)[n]` of the cone triangles of specialization, from
`Langlands.DerivedCone.derivedConeTriangleShiftIso`. -/
abbrev chartConeTriangleShiftIso (n : ℤ) :=
  derivedConeTriangleShiftIso (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
    (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)) n

/-- The first component of the shift isomorphism of the cone triangles is the shift compatibility
of `Li^*`. -/
theorem chartConeTriangleShiftIso_hom₁ (n : ℤ)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app K).hom₁ ≫
        ((chartConeTriangleπ₁Iso Λ f).hom.app K) ⟦n⟧' =
      (chartConeTriangleπ₁Iso Λ f).hom.app (K⟦n⟧) ≫
        (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).commShiftIso n).hom.app K :=
  unitConeπ₁Iso_shift (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit) n K

/-- The underlying morphism of `chartNearbyShiftIso`. -/
theorem chartNearbyShiftIso_hom (n : ℤ)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    (chartNearbyShiftIso Λ f K n).hom =
      L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
        (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).map
          ((L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).commShiftIso n).hom.app K) ≫
          (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).commShiftIso n).hom.app _) ≫
        (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).commShiftIso n).hom.app _ :=
  rfl

/-- The shift compatibility of `Lj^* ⋙ Rj_* ⋙ Li^*` is `chartNearbyShiftIso`. -/
theorem chartNearbyShiftIso_hom_eq (n : ℤ)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    ((L(((traitNearbyModel ι f).j)^*⟦Λ⟧) ⋙ R(((traitNearbyModel ι f).j)_*⟦Λ⟧) ⋙
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧)).commShiftIso n).hom.app K =
      (chartNearbyShiftIso Λ f K n).hom := by
  have e : (L(((traitNearbyModel ι f).j)^*⟦Λ⟧).commShiftIso n).hom.app K =
      (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).commShiftIso n).hom.app K :=
    eq_of_heq (app_heq_of_heq (L(((traitNearbyModel ι f).j)^*⟦Λ⟧).commShiftIso n).hom
      (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).commShiftIso n).hom rfl rfl HEq.rfl K)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app,
    chartNearbyShiftIso_hom, e]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map_comp _ _).symm)

section

variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The second component of the shift isomorphism of the cone triangles is, for an even shift, the
shift compatibility `chartNearbyShiftIso` of the nearby cycles. -/
theorem chartConeTriangleShiftIso_hom₂ (n : ℤ) (hn : Even n)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app K).hom₂ ≫
        ((chartConeTriangleπ₂Iso Λ f h).hom.app K) ⟦n⟧' =
      (chartConeTriangleπ₂Iso Λ f h).hom.app (K⟦n⟧) ≫ (chartNearbyShiftIso Λ f K n).hom := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  rw [← chartNearbyShiftIso_hom_eq]
  exact unitConeπ₂Iso_shift (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j) n
    (fun Y => ((upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j).mapHomotopyCategory
      (ComplexShape.up ℤ)).derivedε_fac_app (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
      (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit
      (((traitNearbyModel ι f).j)_*⟦Λ⟧).rightDerivedFunctorUnit Y)
    (Int.negOnePow_even n hn) K

end

/-- The composition isomorphism `L(pq)^* ≅ Lq^* ⋙ Lp^*` of a factorization `p ≫ q = pq` commutes
with the shifts. -/
theorem commShift_leftDerivedUpperStarCompOfEq_inv {B₀ B₁ B₂ : Scheme.{u}} {p : B₀ ⟶ B₁}
    {q : B₁ ⟶ B₂} {pq : B₀ ⟶ B₂} (hpq : p ≫ q = pq) :
    NatTrans.CommShift (leftDerivedUpperStarCompOfEq Λ hpq).inv ℤ := by
  subst hpq
  exact NatTrans.CommShift.of_iso_inv (leftDerivedUpperStarComp Λ p q) ℤ

/-- **The shift comparison of the chosen vanishing cycles.** The map `Φ(K[n]) ⟶ Φ(K)[n]`
obtained from the third component of the shift isomorphism `chartConeTriangleShiftIso` of the cone
triangles of specialization, by conjugation with the comparison isomorphisms of the functorial cone
of specialization (`FunctorialCone.shiftTransport`). -/
def chartVanishingShiftMap (n : ℤ)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartVanishingCycles Λ f (K⟦n⟧) ⟶ (chartVanishingCycles Λ f K) ⟦n⟧ :=
  FunctorialCone.shiftTransport (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f strictTraitGenericPointsWeaklyEtale)
    (chartConeTriangle_mor₁ Λ f strictTraitGenericPointsWeaklyEtale)
    (chartConeTriangle_distinguished Λ f) (chartVanishingTriangle_distinguished Λ (ι := ι) f) n
    ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app K)

/-- For an even shift, `chartVanishingShiftMap` is a shift comparison in the sense of
`IsChartVanishingShift`. -/
theorem isChartVanishingShift_chartVanishingShiftMap (n : ℤ) (hn : Even n)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    IsChartVanishingShift Λ f K n (chartVanishingShiftMap Λ f n K) := by
  exact ⟨FunctorialCone.isIso_shiftTransport (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
      (chartConeTriangleπ₂Iso Λ f strictTraitGenericPointsWeaklyEtale)
      (chartConeTriangle_mor₁ Λ f strictTraitGenericPointsWeaklyEtale)
      (chartConeTriangle_distinguished Λ f) (chartVanishingTriangle_distinguished Λ (ι := ι) f) n
      ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app K)
      (Iso.isIso_hom ((chartConeTriangleShiftIso Λ (ι := ι) f n).app K)),
    FunctorialCone.exists_triangleHom_shiftTransport (chartConeTriangle Λ f)
      (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f strictTraitGenericPointsWeaklyEtale)
      (chartConeTriangle_mor₁ Λ f strictTraitGenericPointsWeaklyEtale)
      (chartConeTriangle_distinguished Λ f) (chartVanishingTriangle_distinguished Λ (ι := ι) f) n
      ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app K) _ _
      (chartConeTriangleShiftIso_hom₁ Λ f n K)
      (chartConeTriangleShiftIso_hom₂ Λ f strictTraitGenericPointsWeaklyEtale n hn K)⟩

set_option maxHeartbeats 1000000 in
/-- **`chartVanishingShiftMap` intertwines the arithmetic actions.** For `σ` fixing `ι`, the
shift comparison, preceded by the map of chosen vanishing cycles induced by the shift
compatibility of the pullback to the strict chart, intertwines the action on `Φ((B[n])^nr)` with
the shift of the action on `Φ(B^nr)`. -/
theorem chartVanishingShiftMap_action
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        ((chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B) ≫
          chartVanishingShiftMap Λ f n (strictChartPullback Λ ι f B)) ≫
        (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app _ ≫
        ((chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale)
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (chartActTriangle Λ f strictTraitGenericPointsWeaklyEtale B σ hσ).hom₃) ⟦n⟧' =
      (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale)
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (chartActTriangle Λ f strictTraitGenericPointsWeaklyEtale (B⟦n⟧) σ hσ).hom₃ ≫
        (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B) ≫
        chartVanishingShiftMap Λ f n (strictChartPullback Λ ι f B) := by
  have hEx : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app
          (strictChartPullback Λ ι f B)).hom₃) ≫
      (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app
        ((chartConeTriangle Λ f).obj (strictChartPullback Λ ι f B)).obj₃ ≫
      (((chartExchange Λ f σ hσ).app (strictChartPullback Λ ι f B)).hom₃) ⟦n⟧' =
    ((chartExchange Λ f σ hσ).app ((strictChartPullback Λ ι f B) ⟦n⟧)).hom₃ ≫
      ((chartConeTriangle Λ f).map
        ((L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).commShiftIso n).hom.app
          (strictChartPullback Λ ι f B))).hom₃ ≫
      ((chartConeTriangleShiftIso Λ (ι := ι) f n).hom.app
        (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).obj
          (strictChartPullback Λ ι f B))).hom₃ :=
    derivedConeTriangleExchange_shift_hom₃
      (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)
      (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)
      (((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧) ((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
      (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
      (unitExchangeSnd (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
        (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
        (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
        (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j))
      (unitExchange_comm _ _ _ _) n
      (upperStarQIso Λ (traitNearbyModelGalois f σ hσ).total)
      (upperStarQIso Λ (strictChartSpecialGalois f σ hσ)) (strictChartPullback Λ ι f B)
  have hc : (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ hσ)).inv.app (B⟦n⟧) ≫
        (L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B =
      L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).map
          ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B) ≫
        (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).commShiftIso n).hom.app
          (strictChartPullback Λ ι f B) ≫
        ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ hσ)).inv.app B) ⟦n⟧' := by
    have e : (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).commShiftIso n).hom.app
          (strictChartPullback Λ ι f B) =
        (L((strictChartGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app
          (strictChartPullback Λ ι f B) :=
      eq_of_heq (app_heq_of_heq
        (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).commShiftIso n).hom
        (L((strictChartGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom rfl rfl HEq.rfl
        (strictChartPullback Λ ι f B))
    have := commShift_leftDerivedUpperStarCompOfEq_inv Λ (strictChartGalois_projection (f := f) σ hσ)
    have h' := NatTrans.shift_app_comm
      (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ hσ)).inv n B
    rw [Functor.commShiftIso_comp_hom_app] at h'
    have h'' := h'.symm.trans (Category.assoc _ _ _)
    exact h''.trans (congrArg (fun x => _ ≫ x ≫ _) e.symm)
  have key := FunctorialCone.shiftTransport_action
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f strictTraitGenericPointsWeaklyEtale)
    (chartConeTriangle_mor₁ Λ f strictTraitGenericPointsWeaklyEtale)
    (chartConeTriangle_distinguished Λ f) (chartVanishingTriangle_distinguished Λ (ι := ι) f) n
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧)
    (chartExchange Λ f σ hσ) (chartConeTriangleShiftIso Λ (ι := ι) f n).hom
    ((L((strictChartProjection ι f)^*⟦Λ⟧).commShiftIso n).hom.app B)
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ hσ)).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ hσ)).inv.app (B⟦n⟧))
  exact key hEx hc

/-- **Shift comparison of the chosen vanishing cycles compatible with the action** (Laumon 1987,
Lemme (2.4.2.1), shifts): `ChartVanishingShiftStatement` holds, with
`θ = chartVanishingShiftMap`. -/
theorem chartVanishingShift : ChartVanishingShiftStatement.{u} := by
  intro Λ _ _ k _ A _ ι X f B n hn
  exact ⟨chartVanishingShiftMap Λ f n (strictChartPullback Λ ι f B),
    isChartVanishingShift_chartVanishingShiftMap Λ f n hn _,
    fun σ hσ => chartVanishingShiftMap_action Λ f B n σ hσ⟩

end Langlands.Henniart.Laumon

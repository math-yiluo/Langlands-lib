import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.CategoryTheory.FunctorialConeExchangeChange
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle

/-!
# The exchange of cone triangles along an endomorphism of a chart model

An endomorphism `φ` of the nearby-cycles model of a strict chart, over endomorphisms `t` of the
chart, `s` of its special fibre and `e` of its geometric generic fibre, gives an exchange of the
cone triangles of specialization when `t` is an isomorphism (`[IsIso t]`), as the arithmetic
automorphisms do in `ChartConeActionTrait`. Its first component is the pullback comparison of the
special fibres. When moreover `e` is an isomorphism (`[IsIso e]`), and given the weak étaleness
of the generic points of strict traits (`StrictTraitGenericPointsWeaklyEtaleStatement`), its
second component is the pullback exchange `φ.pullbackExchange` of nearby cycles. Followed by the
cone triangle of an isomorphism `c : Lt^* P ≅ P'`, it is a morphism from the pullback along `s` of
the cone triangle at `P` to the cone triangle at `P'`, with the corresponding three components;
under `[IsIso t]` and `[IsIso e]` its transport to the vanishing-cycles triangles has an
invertible third component.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)

section Model

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (t : (traitNearbyModel ι f).total ⟶ (traitNearbyModel ι f).total)
  (s : strictChartSpecial ι f ⟶ strictChartSpecial ι f)
  (e : (traitNearbyModel ι f).generic ⟶ (traitNearbyModel ι f).generic)
  (hj : e ≫ (traitNearbyModel ι f).j = (traitNearbyModel ι f).j ≫ t)
  (hi : s ≫ (traitNearbyModel ι f).i = (traitNearbyModel ι f).i ≫ t)

/-- The endomorphism of the nearby-cycles model of a strict chart given by endomorphisms `t` of
the chart, `s` of its special fibre and `e` of its geometric generic fibre compatible with the
inclusions. -/
@[simps]
def chartModelHom : (traitNearbyModel ι f).Hom (traitNearbyModel ι f) t s where
  total := t
  generic := e
  comm_j := hj
  comm_i := hi
  comm_ε := hj

section Exchange

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

include e hj hi in
/-- The exchange of the cone triangles of specialization along an endomorphism of the
nearby-cycles model of a strict chart. -/
def chartModelExchange [IsIso t] :
    traitConeTriangle Λ f ⋙ L((s)^*⟦Λ⟧).mapTriangle ⟶
      L((t)^*⟦Λ⟧) ⋙ traitConeTriangle Λ f :=
  genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j (CommSq.mk hi.symm)
    (CommSq.mk hj)

/-- The first component of the exchange is the pullback comparison of the special fibres. -/
theorem chartModelExchange_hom₁ [IsIso t]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    L((s)^*⟦Λ⟧).map ((chartConeTriangleπ₁Iso Λ f).inv.app K) ≫
        ((chartModelExchange Λ f t s e hj hi).app K).hom₁ ≫
        (chartConeTriangleπ₁Iso Λ f).hom.app (L((t)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ (CommSq.mk hi.symm)).hom.app K :=
  genExchange_hom₁ Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j (CommSq.mk hi.symm)
    (CommSq.mk hj) K

/-- The pullback exchange of an endomorphism of the chart model is the derived exchange of the
targets of the units, built from the pullback comparisons of its squares. -/
theorem chartModelPullbackExchange_eq :
    (chartModelHom f t s e hj hi).pullbackExchange Λ =
      derivedUnitExchangeSnd
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
        (pullbackSquareComparison Λ (CommSq.mk hi.symm)).hom
        (pullbackSquareComparison Λ (CommSq.mk hj)) := by
  have he : pullbackSquareComparison Λ (chartModelHom f t s e hj hi).commSq_ε =
      (pullbackSquareComparison Λ (chartModelHom f t s e hj hi).commSq_j).symm :=
    pullbackSquareComparison_flip Λ (chartModelHom f t s e hj hi).commSq_j
  unfold NearbyCyclesModel.Hom.pullbackExchange
  rw [he]
  rfl

/-- The second component of the exchange is the pullback exchange of nearby cycles. -/
theorem chartModelExchange_hom₂ (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    [IsIso t] [IsIso e]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    L((s)^*⟦Λ⟧).map ((chartConeTriangleπ₂Iso Λ f h).inv.app K) ≫
        ((chartModelExchange Λ f t s e hj hi).app K).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ f h).hom.app (L((t)^*⟦Λ⟧).obj K) =
      ((chartModelHom f t s e hj hi).pullbackExchange Λ).app K := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  have hx := genExchange_hom₂ Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (CommSq.mk hi.symm) (CommSq.mk hj) K
  rw [chartModelPullbackExchange_eq Λ f t s e hj hi]
  exact hx

end Exchange

variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (P P' : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
    (condensedRingObj Λ (traitNearbyModel ι f).total)))
  (c : L((t)^*⟦Λ⟧).obj P ≅ P')

include e hj hi h in
/-- The morphism from the pullback along `s` of the cone triangle at `P` to the cone triangle at
`P'`: the exchange followed by the cone triangle of `c : Lt^* P ≅ P'`. -/
def chartModelConeTriangleHom [IsIso t] :
    (L((s)^*⟦Λ⟧)).mapTriangle.obj ((chartSpecializationCone Λ f h).triangle P) ⟶
      (chartSpecializationCone Λ f h).triangle P' :=
  FunctorialCone.exchangeTriangle₂
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f h) (chartConeTriangle_mor₁ Λ f h)
    (chartConeTriangle_distinguished Λ f) (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f h) (chartConeTriangle_mor₁ Λ f h)
    (chartConeTriangle_distinguished Λ f) _ _ (chartModelExchange Λ f t s e hj hi) P P' c.hom

theorem chartModelConeTriangleHom_hom₁ [IsIso t] :
    (chartModelConeTriangleHom Λ f t s e hj hi h P P' c).hom₁ =
      (pullbackSquareComparison Λ (CommSq.mk hi.symm)).hom.app P ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map c.hom :=
  FunctorialCone.exchangeTriangle₂_hom₁
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartModelExchange_hom₁ Λ f t s e hj hi) P P' c.hom

theorem chartModelConeTriangleHom_hom₂ [IsIso t] [IsIso e] :
    (chartModelConeTriangleHom Λ f t s e hj hi h P P' c).hom₂ =
      ((chartModelHom f t s e hj hi).pullbackExchange Λ).app P ≫
        ((traitNearbyModel ι f).nearbyCycles Λ).map c.hom :=
  FunctorialCone.exchangeTriangle₂_hom₂
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartModelExchange_hom₂ Λ f t s e hj hi h) P P' c.hom

theorem chartModelConeTriangleHom_hom₃ [IsIso t] :
    (chartModelConeTriangleHom Λ f t s e hj hi h P P' c).hom₃ =
      ((chartModelExchange Λ f t s e hj hi).app P).hom₃ ≫ ((chartConeTriangle Λ f).map c.hom).hom₃ :=
  FunctorialCone.exchangeTriangle₂_hom₃
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The pullback exchange of nearby cycles along an endomorphism of the chart model which is an
isomorphism on the total space and on the geometric generic fibre is an isomorphism. -/
theorem isIso_chartModelPullbackExchange [IsIso t] [IsIso e] :
    IsIso ((chartModelHom f t s e hj hi).pullbackExchange Λ) := by
  have hT : IsIso (chartModelHom f t s e hj hi).total := ‹IsIso t›
  have hG : IsIso (chartModelHom f t s e hj hi).generic := ‹IsIso e›
  exact NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion Λ _
    (IsPullback.of_horiz_isIso ⟨(chartModelHom f t s e hj hi).comm_j⟩)

/-- The pullback comparison of the special-fibre square of `chartModelHom` is that of the square
`hi`. -/
theorem chartModelHom_commSq_i :
    pullbackSquareComparison Λ (chartModelHom f t s e hj hi).commSq_i =
      pullbackSquareComparison Λ (CommSq.mk hi.symm) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- **The exchange on the chosen vanishing-cycles triangles.** For an endomorphism of the chart
model which is an isomorphism on the total space and on the geometric generic fibre, and an
isomorphism `c : Lt^* P ≅ P'`, there is a morphism from the pullback along `s` of the
vanishing-cycles triangle of `P` to that of `P'` whose first component is the pullback comparison
of the special fibres followed by the derived special-fibre pullback `(L i^*).map c.hom`, whose
second component is the pullback exchange of nearby cycles followed by the nearby-cycles map
`Ψ.map c.hom`, and whose third component is the transport of the third component of
`chartModelConeTriangleHom`; it is an isomorphism. -/
theorem exists_chartModelVanishingTriangleHom [IsIso t] [IsIso e] :
    ∃ θ : (L((s)^*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f P) ⟶
        chartVanishingTriangle Λ f P',
      θ.hom₁ = (pullbackSquareComparison Λ (chartModelHom f t s e hj hi).commSq_i).hom.app P ≫
          L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map c.hom ∧
        θ.hom₂ = ((chartModelHom f t s e hj hi).pullbackExchange Λ).app P ≫
          ((traitNearbyModel ι f).nearbyCycles Λ).map c.hom ∧
        θ.hom₃ = (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ f) L((s)^*⟦Λ⟧)
          (chartModelConeTriangleHom Λ f t s e hj hi h P P' c).hom₃ ∧
        IsIso θ.hom₃ := by
  obtain ⟨θ, h₁, h₂, h₃⟩ := (chartSpecializationCone Λ f h).exists_mapTriangle_hom_transportHom
    (chartVanishingTriangle_distinguished Λ f) (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ f) L((s)^*⟦Λ⟧)
    (chartModelConeTriangleHom Λ f t s e hj hi h P P' c)
  have e₁₀ := h₁.trans (chartModelConeTriangleHom_hom₁ Λ f t s e hj hi h P P' c)
  have e₁ := e₁₀.trans
    (congrArg (fun i => i.hom.app P ≫ L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map c.hom)
      (chartModelHom_commSq_i Λ f t s e hj hi)).symm
  have e₂ := h₂.trans (chartModelConeTriangleHom_hom₂ Λ f t s e hj hi h P P' c)
  have := isIso_chartModelPullbackExchange Λ f t s e hj hi
  have i₁ : IsIso θ.hom₁ := by rw [e₁₀]; infer_instance
  have i₂ : IsIso θ.hom₂ := by
    rw [e₂]
    have ia := NatIso.isIso_app_of_isIso ((chartModelHom f t s e hj hi).pullbackExchange Λ) P
    exact IsIso.comp_isIso' ia (((traitNearbyModel ι f).nearbyCycles Λ).mapIso c).isIso_hom
  exact ⟨θ, e₁, e₂, h₃, isIso₃_of_isIso₁₂ θ
    ((L((s)^*⟦Λ⟧)).map_distinguished _ (chartVanishingTriangle_distinguished Λ f P))
    (chartVanishingTriangle_distinguished Λ f P') i₁ i₂⟩

end Model

end Langlands.Henniart.Laumon

import Langlands.Correspondence.Laumon.ChartConeChangeCommute
import Langlands.Correspondence.Laumon.ChartVanishingBaseChange
import Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois
import Langlands.CategoryTheory.FunctorialConeTransportSquares
import Langlands.Tactic.ApplySyntactic

/-!
# The base change of vanishing cycles of two strict charts intertwines the Galois actions
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

open private strictChartBaseChangeInputSquare from
  Langlands.Correspondence.Laumon.StrictTraitBaseChange

section Abstract

universe v₀ v₁ u₀ u₁

variable {C₀ : Type u₀} {_ : Category.{v₀} C₀} {C : Type u₁} {_ : Category.{v₁} C}

/-- An intertwining relation `w ≫ T(y₀) ≫ v₀ = r ≫ F(v₀) ≫ a'₀`, rewritten along `y = y₀`,
`v = v₀`, `a' = a'₀` and followed by a map `m` with `F(m) ≫ a = a' ≫ m`, gives the intertwining
relation of `v ≫ m`. -/
theorem comp_map_comp_comp_eq_of_comm_of_eq (F : C ⥤ C) (T : C₀ ⥤ C) {Q R : C₀} {P M M' : C}
    {w : P ⟶ T.obj Q} {y y₀ : Q ⟶ R} {v v₀ : T.obj R ⟶ M} {r : P ⟶ F.obj (T.obj R)}
    {a' a'₀ : F.obj M ⟶ M} {m : M ⟶ M'} {a : F.obj M' ⟶ M'} (hy : y = y₀) (hv : v = v₀)
    (ha' : a' = a'₀) (h : w ≫ T.map y₀ ≫ v₀ = r ≫ F.map v₀ ≫ a'₀)
    (hm : F.map m ≫ a = a' ≫ m) :
    w ≫ T.map y ≫ v ≫ m = r ≫ F.map (v ≫ m) ≫ a := by
  subst hy hv ha'
  exact Langlands.CategoryTheory.comp_comp_comp_eq_of_comm F h hm

/-- An intertwining relation `e₁ ≫ F(x₀) ≫ c₀ = e₂ ≫ G(c₀) ≫ a₀`, rewritten along `x = x₀`,
`c = c₀` and `a = a₀`. -/
theorem comp_map_comp_eq_comp_map_comp_of_eq {D : Type u₁} {_ : Category.{v₁} D} (F : C₀ ⥤ D)
    (G : D ⥤ D) {P : D} {X Y : C₀} {Z : D} (e₁ : P ⟶ F.obj X) (e₂ : P ⟶ G.obj (F.obj Y))
    {x x₀ : X ⟶ Y} {c c₀ : F.obj Y ⟶ Z} {a a₀ : G.obj Z ⟶ Z} (hx : x = x₀) (hc : c = c₀)
    (ha : a = a₀) (h : e₁ ≫ F.map x₀ ≫ c₀ = e₂ ≫ G.map c₀ ≫ a₀) :
    e₁ ≫ F.map x ≫ c = e₂ ≫ G.map c ≫ a := by
  subst hx hc ha
  exact h

end Abstract

section Forms

attribute [-instance] ModuleRingedComparison.compactInternalHasDerivedCategory
  ModuleRingedComparison.compactInternalDerivedCategory
  ModuleRingedComparison.compactInternalDerivedMonoidal
  ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

/-- The action of `σ` on the third vertices of the cone triangles of a strict chart is the map of
third vertices of the change of chart from the chart to itself along the Galois squares. -/
theorem chartAct_eq_exchangeAct₂ {k : Type u} [Field k] {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    chartAct Λ f B σ hσ =
      FunctorialCone.exchangeAct₂
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
        (chartChangeExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
          (traitNearbyModel ι f).i (traitNearbyModel ι f).j
          (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j)
        (L((strictChartProjection ι f)^*⟦Λ⟧).obj B)
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B) :=
  rfl


section

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (σ : Gal(endGenericClosure k/endField k)) (h₀ : (strictRingGalois σ).comp ι₀ = ι₀)
  (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)

/-- The map of third vertices of the base change of the strict charts is that of the change of
chart along the squares of `strictChartBaseChangeModelHom`, at the pullback of `B`, followed by
the pullback comparison of the input square. -/
theorem strictChartBaseChangeExchangeAct₂_eq :
    FunctorialCone.exchangeAct₂ (chartConeTriangle Λ (ι := ι₀) f)
        (chartConeTriangle Λ (ι := ι₁) (chartBaseChangeMap r f))
        (strictChartBaseChangeExchange r f ι₀ ι₁ h Λ) (strictChartPullback Λ ι₀ f B)
        (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom =
      FunctorialCone.exchangeAct₂
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j))
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
        (chartChangeExchange Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
          (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
          (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j)
        (L((strictChartProjection ι₀ f)^*⟦Λ⟧).obj B)
        ((pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app B) :=
  rfl

/-- `strictChartBaseChangeConeTriangle_hom₃_comm` with the actions and the base change written as
maps of third vertices of changes of chart. -/
theorem strictChartBaseChangeConeTriangle_hom₃_comm_aux :
    (leftDerivedUpperStarCompOfEq Λ
        (strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁).w).hom.app
        ((chartSpecializationCone Λ (ι := ι₀) f hW).functor.obj (strictChartPullback Λ ι₀ f B)) ≫
      L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        (FunctorialCone.exchangeAct₂
          (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j))
          (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j))
          (chartChangeExchange Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
            (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
            (traitNearbyModelGalois f σ h₀).commSq_i (traitNearbyModelGalois f σ h₀).commSq_j)
          (L((strictChartProjection ι₀ f)^*⟦Λ⟧).obj B)
          ((leftDerivedUpperStarCompOfEq Λ
            (strictChartGalois_projection (ι := ι₀) (f := f) σ h₀)).inv.app B)) ≫
      FunctorialCone.exchangeAct₂
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j))
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
        (chartChangeExchange Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
          (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
          (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j)
        (L((strictChartProjection ι₀ f)^*⟦Λ⟧).obj B)
        ((pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app B) =
    (leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ ≫
          strictChartBaseChangeSpecial r f ι₀ ι₁ h = _)).hom.app
        ((chartSpecializationCone Λ (ι := ι₀) f hW).functor.obj (strictChartPullback Λ ι₀ f B)) ≫
      L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧).map
        (FunctorialCone.exchangeAct₂
          (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j))
          (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
            (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
          (chartChangeExchange Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
            (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
            (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
            (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
            (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j)
          (L((strictChartProjection ι₀ f)^*⟦Λ⟧).obj B)
          ((pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app
            B)) ≫
      FunctorialCone.exchangeAct₂
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
        (derivedConeTriangle (genUnit Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
        (chartChangeExchange Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
          (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
          (traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_i
          (traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_j)
        (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).obj
          (chartBaseChangePullback r f Λ B))
        ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection
          (ι := ι₁) (f := chartBaseChangeMap r f) σ h₁)).inv.app
            (chartBaseChangePullback r f Λ B)) := by
  apply_syntactic_congr exchangeAct₂_chartChangeExchange_comm_of_coherence Λ
    (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
    (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i
    (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j
    (traitNearbyModelGalois f σ h₀).commSq_i (traitNearbyModelGalois f σ h₀).commSq_j
    (traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_i
    (traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_j
    ((traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_i.vert_comp
      (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i)
    ((traitNearbyModelGalois (chartBaseChangeMap r f) σ h₁).commSq_j.horiz_comp
      (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j)
    rfl (strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁).symm rfl
    (strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁).w rfl
    (strictChartBaseChangeGeneric_galois r f ι₀ ι₁ h σ h₀ h₁).symm
    (L((strictChartProjection ι₀ f)^*⟦Λ⟧).obj B)
    (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).obj
      (chartBaseChangePullback r f Λ B))
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι₀) (f := f) σ h₀)).inv.app B)
    ((pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app B)
    ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection
      (ι := ι₁) (f := chartBaseChangeMap r f) σ h₁)).inv.app (chartBaseChangePullback r f Λ B))
    (leftDerivedUpperStarCompOfEq_pullbackSquareComparison_coherence Λ rfl
      (strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁).symm
      (strictChartGalois_projection σ h₀) (strictChartGalois_projection σ h₁)
      (strictChartBaseChangeInputSquare r f ι₀ ι₁ h) B)

end

end Forms

section Galois

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (σ : Gal(endGenericClosure k/endField k)) (h₀ : (strictRingGalois σ).comp ι₀ = ι₀)
  (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)

/-- On the third vertices of the cone triangles of specialization, the base change of the strict
charts intertwines the actions of `σ`: `L(b)^*` of the action on the original strict chart,
followed by the base change, equals `L(s₁)^*` of the base change followed by the action on the
changed strict chart, up to the identifications of `L(s₁ ≫ b)^* = L(b ≫ s₀)^*`. -/
theorem strictChartBaseChangeConeTriangle_hom₃_comm :
    (leftDerivedUpperStarCompOfEq Λ
        (strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁).w).hom.app
        ((chartSpecializationCone Λ (ι := ι₀) f hW).functor.obj (strictChartPullback Λ ι₀ f B)) ≫
      L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        (chartActTriangle Λ f hW B σ h₀).hom₃ ≫
      (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₃ =
    (leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ ≫
          strictChartBaseChangeSpecial r f ι₀ ι₁ h = _)).hom.app
        ((chartSpecializationCone Λ (ι := ι₀) f hW).functor.obj (strictChartPullback Λ ι₀ f B)) ≫
      L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧).map
        (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₃ ≫
      (chartActTriangle Λ (chartBaseChangeMap r f) hW (chartBaseChangePullback r f Λ B) σ
        h₁).hom₃ := by
  apply_syntactic_congr comp_map_comp_eq_comp_map_comp_of_eq
  rotate_left 3
  · exact (chartActTriangle_hom₃ Λ f hW B σ h₀).trans (chartAct_eq_exchangeAct₂ f Λ B σ h₀)
  · exact (strictChartBaseChangeConeTriangle_hom₃ r f ι₀ ι₁ h Λ hW B).trans
      (strictChartBaseChangeExchangeAct₂_eq r f ι₀ ι₁ h Λ B)
  · exact (chartActTriangle_hom₃ Λ (chartBaseChangeMap r f) hW (chartBaseChangePullback r f Λ B) σ
      h₁).trans (chartAct_eq_exchangeAct₂ (chartBaseChangeMap r f) Λ
        (chartBaseChangePullback r f Λ B) σ h₁)
  apply_syntactic_congr strictChartBaseChangeConeTriangle_hom₃_comm_aux r f ι₀ ι₁ h Λ hW B σ h₀ h₁

/-- On the vanishing cycles, the comparison `strictChartBaseChangeVanishing` intertwines the
actions of `σ` transported from the cone triangles of specialization: `L(b)^*` of the action on
the original strict chart, followed by the comparison, equals `L(s₁)^*` of the comparison followed
by the action on the changed strict chart, up to the identifications of `L(s₁ ≫ b)^*` with
`L(b)^* L(s₀)^*` and with `L(s₁)^* L(b)^*`. -/
theorem strictChartBaseChangeVanishing_comm :
    (leftDerivedUpperStarCompOfEq Λ
        (strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁).w).hom.app
        (vanishingCycles Λ (ι := ι₀) f B) ≫
      L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        ((chartSpecializationCone Λ (ι := ι₀) f hW).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
          (chartSpecializationCone Λ (ι := ι₀) f hW)
          (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
          L((strictChartSpecialGalois f σ h₀)^*⟦Λ⟧) (chartActTriangle Λ f hW B σ h₀).hom₃) ≫
      strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B =
    (leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ ≫
          strictChartBaseChangeSpecial r f ι₀ ι₁ h = _)).hom.app
        (vanishingCycles Λ (ι := ι₀) f B) ≫
      L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧).map
        (strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B) ≫
      (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧)
        (chartActTriangle Λ (chartBaseChangeMap r f) hW (chartBaseChangePullback r f Λ B) σ
          h₁).hom₃ := by
  unfold strictChartBaseChangeVanishing
  apply_syntactic_congr FunctorialCone.app_comp_map_transportHom_comp_transportHom
  apply_syntactic_congr strictChartBaseChangeConeTriangle_hom₃_comm r f ι₀ ι₁ h Λ hW B σ h₀ h₁

/-- The intertwining relation of `strictChartBaseChangeVanishing_comm` for maps `S₀`, `S₁` of
vanishing cycles whose actions at `B` and at its pullback `B'` are the transported actions of the
cone triangles, for a map `v` equal to the comparison, followed by the map `S₁(e)` of a morphism
`e : B' ⟶ B₁` that intertwines the actions of `S₁`. -/
theorem strictChartBaseChangeVanishing_act_comm (S₀ : VanishingCyclesMaps ι₀ f)
    (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
    {B₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
      (condensedRingObj Λ (chartBaseChange r f)))}
    (e : chartBaseChangePullback r f Λ B ⟶ B₁)
    (v : L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι₀) f B) ⟶
      vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) (chartBaseChangePullback r f Λ B))
    (hv : v = strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B)
    (hS₀ : S₀.act Λ B σ h₀ =
      (chartSpecializationCone Λ (ι := ι₀) f hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
        (chartSpecializationCone Λ (ι := ι₀) f hW)
        (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
        L((strictChartSpecialGalois f σ h₀)^*⟦Λ⟧) (chartActTriangle Λ f hW B σ h₀).hom₃)
    (hS₁ : S₁.act Λ (chartBaseChangePullback r f Λ B) σ h₁ =
      (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧)
        (chartActTriangle Λ (chartBaseChangeMap r f) hW (chartBaseChangePullback r f Λ B) σ
          h₁).hom₃)
    (hm : L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧).map
        (S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e)) ≫
          S₁.act Λ B₁ σ h₁ =
      S₁.act Λ (chartBaseChangePullback r f Λ B) σ h₁ ≫
        S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e)) :
    (leftDerivedUpperStarCompOfEq Λ
        (strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁).w).hom.app
        (vanishingCycles Λ (ι := ι₀) f B) ≫
      L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map (S₀.act Λ B σ h₀) ≫ v ≫
        S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e) =
    (leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ ≫
          strictChartBaseChangeSpecial r f ι₀ ι₁ h = _)).hom.app
        (vanishingCycles Λ (ι := ι₀) f B) ≫
      L((strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁)^*⟦Λ⟧).map
        (v ≫ S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map e)) ≫
        S₁.act Λ B₁ σ h₁ := by
  apply_syntactic_congr comp_map_comp_comp_eq_of_comm_of_eq _ _ hS₀ hv hS₁
    (strictChartBaseChangeVanishing_comm r f ι₀ ι₁ h Λ hW B σ h₀ h₁) hm

end Galois

end Langlands.Henniart.Laumon

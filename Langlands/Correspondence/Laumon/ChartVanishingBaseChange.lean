import Langlands.Correspondence.Laumon.StrictChartBaseChangeCone
import Langlands.Correspondence.Laumon.LocalFourierBaseChange

/-!
# Base change of the vanishing-cycles triangles of two strict charts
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

open private strictChartBaseChangeInputSquare from Langlands.Correspondence.Laumon.StrictTraitBaseChange

section General

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- The comparison of vanishing cycles under strict chart base change: the third component of
`strictChartBaseChangeConeTriangle`, transported from the third vertices of the specialization
cones to the chosen vanishing cycles. -/
def strictChartBaseChangeVanishing :
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι₀) f B) ⟶
      vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) (chartBaseChangePullback r f Λ B) :=
  (chartSpecializationCone Λ (ι := ι₀) f hW).transportHom
    (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
    (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
    (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧)
    (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₃

/-- The comparison of vanishing cycles under strict chart base change is an isomorphism. -/
instance isIso_strictChartBaseChangeVanishing :
    IsIso (strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B) := by
  have h₃ := isIso_strictChartBaseChangeConeTriangle_hom₃ r f ι₀ ι₁ h Λ hW B
  unfold strictChartBaseChangeVanishing FunctorialCone.transportHom
  exact IsIso.comp_isIso' (Iso.isIso_hom (Functor.mapIso _ _))
    (IsIso.comp_isIso' h₃ (Iso.isIso_inv _))

/-- The third component of the morphism of cone triangles is the map of third vertices of the
exchange followed by the identification of the strict inputs. -/
theorem strictChartBaseChangeConeTriangle_hom₃ :
    (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₃ =
      FunctorialCone.exchangeAct₂ (chartConeTriangle Λ (ι := ι₀) f)
        (chartConeTriangle Λ (ι := ι₁) (chartBaseChangeMap r f))
        (strictChartBaseChangeExchange r f ι₀ ι₁ h Λ) (strictChartPullback Λ ι₀ f B)
        (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom :=
  FunctorialCone.exchangeTriangle₂_hom₃
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι₀ f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ
      (strictChartSpecial ι₁ (chartBaseChangeMap r f)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The identification of the strict inputs is natural in the input. -/
theorem strictChartBaseChangeInputIso_hom_eq :
    (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom =
      (pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app B :=
  rfl

/-- The comparison of vanishing cycles is natural in the input: it intertwines the maps of
vanishing cycles transported from the specialization cones of the two strict charts. -/
theorem strictChartBaseChangeVanishing_naturality
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B') :
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        ((chartSpecializationCone Λ (ι := ι₀) f hW).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
          (L((strictChartProjection ι₀ f)^*⟦Λ⟧).map g)) ≫
        strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B' =
      strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B ≫
        (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
          (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map
            (L((chartBaseChangeProjection r f)^*⟦Λ⟧).map g)) := by
  unfold strictChartBaseChangeVanishing
  refine FunctorialCone.transportHom_naturality (chartSpecializationCone Λ (ι := ι₀) f hW)
    (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
    (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
    (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧) _ _ _ _ ?_
  rw [strictChartBaseChangeConeTriangle_hom₃, strictChartBaseChangeConeTriangle_hom₃]
  exact FunctorialCone.exchangeAct₂_naturality (chartConeTriangle Λ (ι := ι₀) f)
    (chartConeTriangle Λ (ι := ι₁) (chartBaseChangeMap r f))
    (strictChartBaseChangeExchange r f ι₀ ι₁ h Λ) L((strictChartProjection ι₀ f)^*⟦Λ⟧)
    (L((chartBaseChangeProjection r f)^*⟦Λ⟧) ⋙
      L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧))
    (pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom g

/-- The base change of the vanishing-cycles triangle exists, with third component the comparison
`strictChartBaseChangeVanishing`. -/
theorem exists_chartBaseChangeExchange :
    ∃ t : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B,
      IsChartBaseChangeExchange r f ι₀ ι₁ h Λ B t ∧
        t.hom₃ = strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B := by
  obtain ⟨θ, h₁, h₂, h₃⟩ :=
    (chartSpecializationCone Λ (ι := ι₀) f hW).exists_mapTriangle_hom_transportHom
      (chartVanishingTriangle_distinguished Λ (ι := ι₀) f)
      (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
      (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
      L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧)
      (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B)
  refine ⟨θ, ⟨h₁.trans (strictChartBaseChangeConeTriangle_hom₁ r f ι₀ ι₁ h Λ hW B),
    h₂.trans (strictChartBaseChangeConeTriangle_hom₂ r f ι₀ ι₁ h Λ hW B), ?_⟩, h₃⟩
  rw [h₃]
  exact isIso_strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B

/-- The base change of the vanishing-cycles triangle of `B` from the strict chart along `ι₀` to
the strict chart of the changed chart along `ι₁`. -/
def chartBaseChangeExchange : ChartBaseChangeExchange r f ι₀ ι₁ h Λ B :=
  (exists_chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B).choose

theorem isChartBaseChangeExchange_chartBaseChangeExchange :
    IsChartBaseChangeExchange r f ι₀ ι₁ h Λ B (chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B) :=
  (exists_chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B).choose_spec.1

theorem chartBaseChangeExchange_hom₃ :
    (chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B).hom₃ =
      strictChartBaseChangeVanishing r f ι₀ ι₁ h Λ hW B :=
  (exists_chartBaseChangeExchange r f ι₀ ι₁ h Λ hW B).choose_spec.2

end General

end Langlands.Henniart.Laumon

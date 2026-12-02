import Langlands.Correspondence.Laumon.VanishingCyclesCoefficientTriangleConjugation

/-!
# Compatibility with coefficient change over the two geometric generic fibres

An invertible comparison of triangles transports the coefficient compatibility
of a system of maps on vanishing cycles to the algebraic geometric generic fibre.
-/

noncomputable section

universe u


open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

namespace VanishingCyclesMaps

/-- Fifth clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_coeff (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hC : S.IsCoefficientCompatible)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
    [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
    ∃ θ : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f K) ⟶
        algebraicChartVanishingTriangle Λ' f ((L(Mod.extendScalars
            (coefficientMap a (strictChart ι f)))).obj K),
      θ.hom₁ = (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K ∧
        θ.hom₂ = (algebraicTraitNearbyModel ι f).extendScalarsComparison a K ∧
        (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (S.generic Λ K) ≫
            θ.hom₃ =
          S.coeff a K ≫ S.generic Λ' ((L(Mod.extendScalars
              (coefficientMap a (strictChart ι f)))).obj K) := by
  intro Λ Λ' _ _ _ _ a _ K
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  obtain ⟨θ', h₁', h₂', h₃'⟩ :=
    hθ Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact exists_algebraicChartVanishingTriangle_coeff Λ S hC a K
    (((hNG k).2 Λ A ι X f).2.2.2 Λ' a K) θ h₁ h₂ h₃ θ' h₁' h₂' h₃'

end VanishingCyclesMaps

end Langlands.Henniart.Laumon

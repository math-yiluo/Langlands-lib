import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreTriangle

/-!
# Conjugating a coefficient comparison of vanishing-cycles triangles

Conjugation transports the coefficient comparison of triangles across the two geometric
generic fibres, using the coefficient comparison of nearby cycles on the second vertex.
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

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Fifth clause of `IsGenericCompatible`: the conjugate of the coefficient comparison by the
generic-fibre comparisons. -/
theorem exists_algebraicChartVanishingTriangle_coeff (S : VanishingCyclesMaps ι f)
    (hC : S.IsCoefficientCompatible)
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι f))))
    (hG : (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
          (nearbyGenericFibreComparison Λ ι f K) ≫
        (algebraicTraitNearbyModel ι f).extendScalarsComparison a K =
      chartNearbyCyclesCoefficientMap f a K ≫
        nearbyGenericFibreComparison Λ' ι f
          ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (h₃ : θ.hom₃ = S.generic Λ K)
    (θ' : chartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) ⟶
      algebraicChartVanishingTriangle Λ' f
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (h₁' : θ'.hom₁ = 𝟙 _)
    (h₂' : θ'.hom₂ = nearbyGenericFibreComparison Λ' ι f
      ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K))
    (h₃' : θ'.hom₃ = S.generic Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)) :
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
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := hC.1 a K
  let F := L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))
  have e := (congrArg F.map h₁).trans (F.map_id _)
  -- the two pullback isomorphisms agree as isomorphisms of functors, so their components agree
  have hX : (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K :=
    eq_of_heq (app_heq_of_heq
      (derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom rfl rfl HEq.rfl K)
  exact Triangle.exists_hom_of_isIso_conj'
    (F.mapTriangle.map θ) θ' φ
    ((derivedUpperStarExtendScalarsIso a (algebraicTraitNearbyModel ι f).i).hom.app K)
    ((algebraicTraitNearbyModel ι f).extendScalarsComparison a K)
    (comp_eq_comp_of_eq_id e h₁' (hX.trans φ₁.symm))
    (comp_eq_comp_of_eq (congrArg F.map h₂) rfl φ₂ h₂' hG)
    (congrArg F.map h₃) φ₃ h₃'

end VanishingCyclesMaps

end Langlands.Henniart.Laumon

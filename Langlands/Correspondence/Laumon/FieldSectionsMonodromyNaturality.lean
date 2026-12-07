import Langlands.Correspondence.Laumon.FieldSectionsMonodromyNatural
import Langlands.Correspondence.Laumon.FieldMonodromy

/-!
# Naturality of the condensed section attached to sections over a separable closure

Let `C, C'` be complexes on `Spec K` and `G, G'` lisse sheaves on `Spec K`, with identifications
`φ : Hⁿ(C) ≅ G` and `φ' : Hⁿ(C') ≅ G'` of condensed models. For morphisms `c : C ⟶ C'` and
`f : G ⟶ G'` with `φ ≫ f = Hⁿ(c) ≫ φ'`, the step `fieldSectionsCondensedSection` of the
identification `fieldSectionsMonodromyHom` carries the postcomposition with `Lq^* c` to the
postcomposition with the pullback of the module object of `f`
(`fieldSectionsCondensedSection_comp_map`). The naturality of `fieldSectionsMonodromyHom` and of
the other steps of its construction is in the module
`Langlands.Correspondence.Laumon.FieldSectionsMonodromyNatural`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] CategoryTheory.catToReflQuiver

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance 30000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "x̄" => fieldGeometricPoint' K Ω

omit [IsSepClosure K Ω] in
/-- `fieldSectionsCondensedSection` carries the postcomposition with `Lq^* c` to the
postcomposition with the pullback of the module object of `f`, when `φ ≫ f = Hⁿ(c) ≫ φ'`. -/
theorem fieldSectionsCondensedSection_comp_map {C C' : DΛ[Λℓ, Spec (.of K)]} (c : C ⟶ C')
    {G G' : LisseSheaf ℓ (Spec (.of K))} (f : G ⟶ G') (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (φ' : (DerivedCategory.homologyFunctor _ n).obj C' ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G'.obj)
    (hc : φ.hom ≫ (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.map f.hom =
      (DerivedCategory.homologyFunctor _ n).map c ≫ φ'.hom)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsCondensedSection ℓ K Ω C' G' n φ' (u ≫ L((specFieldMap K Ω)^*⟦Λℓ⟧).map c) =
      fieldSectionsCondensedSection ℓ K Ω C G n φ u ≫
        (x̄)^*⟦Λℓ⟧.map ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.map f.hom) := by
  have e₁ := schemeSectionsTransport_comp_map Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
    (specFieldMap_comp_specFieldMap K Ω) n c u
  have e₂ := sepClosedSectionsHomology_comp_map ℓ x̄ n c
    (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
      (specFieldMap_comp_specFieldMap K Ω) n u)
  unfold fieldSectionsCondensedSection
  rw [e₁, e₂, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hc]

end Field

end Langlands.Henniart.Laumon

import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import WeilConjectures.ZetaFunction.WeilObjectOfLisseLocalGalois

/-!
# Lisse lines at separably closed points

A lisse `ℚ̄_ℓ`-sheaf `H` on a scheme `X` becomes constant at a separably closed point
`x : Spec Ω ⟶ X`: its pullback is a finite direct sum of copies of `ℚ̄_ℓ`
(`IsAdicLisseSheaf.exists_upperStar_iso_biproduct_unit`). When the global sections of the pullback
are one-dimensional, the sum has one summand, and the pullback of the condensed model of `H` is the
unit module. This module records the consequences for derived pullbacks along maps `s ≫ x` that
factor through such a point, and specializes them to the spectrum of a perfect field `k`, where
every map `Spec Ω ⟶ Spec k` from a separably closed field factors through the geometric point
`fieldGeometricPoint k (AlgebraicClosure k)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Unit

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- A trivialization `x^* M ≅ 𝟙` of a pulled-back module object gives a trivialization of its
pullback along `s ≫ x`: `(s ≫ x)^* M ≅ s^* x^* M ≅ s^* 𝟙 ≅ 𝟙`, by the composition isomorphism and
the unit comparison of the monoidal functor `s^*`. -/
def upperStarCompObjIsoTensorUnit {T S X : Scheme.{u}} (s : T ⟶ S) (x : S ⟶ X)
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (e : (x)^*⟦Λ⟧.obj M ≅ 𝟙_ _) :
    (s ≫ x)^*⟦Λ⟧.obj M ≅ 𝟙_ _ :=
  (upperStarComp Λ s x).app M ≪≫ (s)^*⟦Λ⟧.mapIso e ≪≫ (Functor.Monoidal.εIso (s)^*⟦Λ⟧).symm

/-- A trivialization `y^* M ≅ 𝟙` of a pulled-back module object gives a trivialization of the
derived pullback of `M` placed in degree `0`: the derived pullback of a complex in degree `0` is
the pullback in degree `0` (pullback of module objects is exact), and the unit in degree `0` is
the unit of the derived category. -/
def leftDerivedUpperStarSingleIsoTensorUnit {S X : Scheme.{u}} (y : S ⟶ X)
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (e : (y)^*⟦Λ⟧.obj M ≅ 𝟙_ _) :
    L((y)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅ 𝟙_ _ :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ y).app _ ≪≫
    ((CondensedRing.upperStar Λ y).mapDerivedCategorySingleFunctor 0).app M ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

end Unit

section SepClosedPoint

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- If the pullback of a lisse `ℓ`-adic sheaf `H` to a separably closed point `x : Spec Ω ⟶ X`
has one-dimensional global sections, then the pullback of the condensed model of `H` along `x` is
isomorphic to the unit module. -/
theorem nonempty_upperStar_condensedMod_iso_tensorUnit {X : Scheme.{u}} {H : AdicSheaf ℓ X}
    (hH : IsAdicLisseSheaf H) (x : Spec (.of Ω) ⟶ X)
    (h1 : Module.finrank (PadicAlgCl ℓ)
      ((adicGlobalSectionsModule ℓ (Spec (.of Ω))).obj ((x)^*ᵃ[ℓ].obj H)) = 1) :
    Nonempty ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
        ((adicSheafEquivCondensedMod ℓ X).functor.obj H) ≅
      𝟙_ (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of Ω))) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of Ω))))) := by
  obtain ⟨r, ⟨eH⟩⟩ := hH.exists_upperStar_iso_biproduct_unit x
  have hr : r = 1 :=
    (finrank_adicGlobalSections_of_iso_biproduct ℓ (Field.toIsField Ω) eH).symm.trans h1
  subst hr
  exact ⟨((adicUpperStarCompCondensedModIso ℓ x).app H).symm ≪≫
    (adicSheafEquivCondensedMod ℓ (Spec (.of Ω))).functor.mapIso (eH ≪≫ biproductUniqueIso _) ≪≫
    adicSheafEquivCondensedModTensorUnitIso ℓ (Spec (.of Ω))⟩

/-- If the pullback of a lisse `ℓ`-adic sheaf `H` to a separably closed point `x : Spec Ω ⟶ X`
has one-dimensional global sections, then for every map `y = s ≫ x` factoring through `x`, the
derived pullback along `y` of the condensed model of `H` in degree `0` is isomorphic to the
unit. -/
theorem nonempty_leftDerivedUpperStar_single_iso_tensorUnit {T X : Scheme.{u}}
    {H : AdicSheaf ℓ X} (hH : IsAdicLisseSheaf H) (x : Spec (.of Ω) ⟶ X)
    (h1 : Module.finrank (PadicAlgCl ℓ)
      ((adicGlobalSectionsModule ℓ (Spec (.of Ω))).obj ((x)^*ᵃ[ℓ].obj H)) = 1)
    (s : T ⟶ Spec (.of Ω)) (y : T ⟶ X) (hy : s ≫ x = y) :
    Nonempty (L((y)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      ((DerivedCategory.singleFunctor _ 0).obj ((adicSheafEquivCondensedMod ℓ X).functor.obj H)) ≅
        𝟙_ _) := by
  subst hy
  obtain ⟨ex⟩ := nonempty_upperStar_condensedMod_iso_tensorUnit hH x h1
  exact ⟨leftDerivedUpperStarSingleIsoTensorUnit _ _ (upperStarCompObjIsoTensorUnit _ s x ex)⟩

end SepClosedPoint

section Field

variable {k : Type u} [Field k] (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- For a perfect field `k`, every map `Spec Ω ⟶ Spec k` from a separably closed field factors
through the geometric point `fieldGeometricPoint k (AlgebraicClosure k)`, whose source is the
spectrum of `AlgebraicClosure (AlgebraicClosure k)`: this field is algebraic, hence separable,
over `k`, so it embeds into `Ω` over `k` (`IsSepClosed.lift`). -/
theorem exists_spec_comp_fieldGeometricPoint [PerfectField k] (φ : k →+* Ω) :
    ∃ s : Spec (.of Ω) ⟶ Spec (.of (AlgebraicClosure (AlgebraicClosure k))),
      s ≫ fieldGeometricPoint k (AlgebraicClosure k) = Spec.map (CommRingCat.ofHom φ) := by
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic k (AlgebraicClosure (AlgebraicClosure k)) :=
    Algebra.IsAlgebraic.trans k (AlgebraicClosure k) _
  let ψ : AlgebraicClosure (AlgebraicClosure k) →ₐ[k] Ω := IsSepClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_⟩
  simp only [fieldGeometricPoint, Scheme.FiniteEtale.pointOfAlgebra, Category.comp_id,
    ← Spec.map_comp]
  congr 1
  ext a
  exact ψ.commutes a

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Lisse lines over a perfect field become trivial over separably closed fields.** Let `G` be
a lisse `ℓ`-adic sheaf on `Spec k`, `k` perfect, whose stalk at the geometric point
`fieldGeometricPoint k (AlgebraicClosure k)` is one-dimensional. Then for every separably closed
field `Ω` and every `φ : k →+* Ω`, the derived pullback of the complex `lisseComplex ℓ _ G` along
`Spec Ω ⟶ Spec k` is isomorphic to the unit. -/
theorem nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit [PerfectField k]
    (G : LisseSheaf ℓ (Spec (.of k)))
    (hG : Module.finrank (PadicAlgCl ℓ)
      (LisseMonodromy.StalkSpace (fieldGeometricPoint k (AlgebraicClosure k)) G) = 1)
    (φ : k →+* Ω) :
    Nonempty (L((Spec.map (CommRingCat.ofHom φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (lisseComplex ℓ (Spec (.of k)) G).obj ≅ 𝟙_ _) := by
  obtain ⟨s, hs⟩ := exists_spec_comp_fieldGeometricPoint Ω φ
  exact nonempty_leftDerivedUpperStar_single_iso_tensorUnit G.property _ hG s _ hs

end Field

end Langlands.Henniart.Laumon

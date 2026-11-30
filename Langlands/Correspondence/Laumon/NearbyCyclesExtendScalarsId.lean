import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullFac

/-!
# Change of coefficients, the identity pullback and nearby cycles

Two facts about the derived extension of scalars `T_a = L(Mod.extendScalars (coefficientMap a _))`
along a map `a : Λ ⟶ Λ'` of commutative condensed rings.

- `derivedUpperStarExtendScalarsIso_id_hom_app_comp`: the weil-conjectures (Pull) isomorphism
  `derivedUpperStarExtendScalarsIso a (𝟙 X) : L(𝟙)^* ⋙ T_a ≅ T_a ⋙ L(𝟙)^*` is compatible with
  the identifications `leftDerivedUpperStarId : L(𝟙)^* ≅ 𝟭`. It follows from the compatibility
  of the (Pull) isomorphisms with composition (`derivedUpperStarExtendScalarsIsoCompCoherence`)
  at `𝟙 ≫ 𝟙`, from the left unit law `leftDerivedUpperStarComp_id_left_app` and from
  `derivedUpperStarExtendScalarsIso_hom_app_eqToHom`, by the diagram chase
  `hom_app_comp_unit_eq_map_of_comp_aux` in arbitrary categories.
- `extendScalarsComparison_naturality`: the weil-conjectures comparison
  `NearbyCyclesModel.extendScalarsComparison a A : T_a Ψ_M A ⟶ Ψ_M (T_a A)` is natural in `A`
  (`comparison_naturality_aux`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-- The abstract form of the compatibility of `δ : L ⋙ T ≅ T ⋙ L'` with unit isomorphisms
`L ≅ 𝟭`, `L' ≅ 𝟭`, deduced from its compatibility with composition isomorphisms
`L₂ ≅ L ⋙ L`, `L₂' ≅ L' ⋙ L'` and the left unit laws. -/
theorem hom_app_comp_unit_eq_map_of_comp_aux {C C' : Type*} [Category C] [Category C']
    {L L₂ : C ⥤ C} {L' L₂' : C' ⥤ C'} {T : C ⥤ C'}
    (I : L ≅ 𝟭 C) (I' : L' ≅ 𝟭 C') (δ : L ⋙ T ≅ T ⋙ L') (δ₂ : L₂ ⋙ T ⟶ T ⋙ L₂')
    (c : L₂ ≅ L ⋙ L) (c' : L₂' ≅ L' ⋙ L') (N : C)
    (εN : L₂.obj N ⟶ L.obj N) (ε'N : L₂'.obj (T.obj N) ⟶ L'.obj (T.obj N))
    (coh : δ₂.app N ≫ c'.hom.app (T.obj N) =
      T.map (c.hom.app N) ≫ δ.hom.app (L.obj N) ≫ L'.map (δ.hom.app N))
    (idl : c.hom.app N ≫ I.hom.app (L.obj N) = εN)
    (idl' : c'.hom.app (T.obj N) ≫ I'.hom.app (L'.obj (T.obj N)) = ε'N)
    (tr : δ₂.app N ≫ ε'N = T.map εN ≫ δ.hom.app N) :
    δ.hom.app N ≫ I'.hom.app (T.obj N) = T.map (I.hom.app N) := by
  have h1 : T.map (c.hom.app N) ≫ T.map (I.hom.app (L.obj N)) ≫ δ.hom.app N =
      T.map (c.hom.app N) ≫ (δ.hom.app (L.obj N) ≫ I'.hom.app (T.obj (L.obj N))) ≫
        δ.hom.app N := by
    have hI' : L'.map (δ.hom.app N) ≫ I'.hom.app (L'.obj (T.obj N)) =
        I'.hom.app (T.obj (L.obj N)) ≫ δ.hom.app N :=
      I'.hom.naturality (δ.hom.app N)
    rw [← T.map_comp_assoc, idl, ← tr, ← idl', ← Category.assoc, coh]
    simp only [Category.assoc, hI']
  have hX : δ.hom.app (L.obj N) ≫ I'.hom.app (T.obj (L.obj N)) = T.map (I.hom.app (L.obj N)) := by
    rw [cancel_epi, cancel_mono] at h1
    exact h1.symm
  have hLI : I.hom.app (L.obj N) = L.map (I.hom.app N) := by
    rw [← cancel_mono (I.hom.app N)]
    exact (I.hom.naturality (I.hom.app N)).symm
  rw [← cancel_epi (T.map (L.map (I.hom.app N)))]
  have hδ : T.map (L.map (I.hom.app N)) ≫ δ.hom.app N =
      δ.hom.app (L.obj N) ≫ L'.map (T.map (I.hom.app N)) :=
    δ.hom.naturality (I.hom.app N)
  have hI'' : L'.map (T.map (I.hom.app N)) ≫ I'.hom.app (T.obj N) =
      I'.hom.app (T.obj (L.obj N)) ≫ T.map (I.hom.app N) :=
    I'.hom.naturality (T.map (I.hom.app N))
  rw [reassoc_of% hδ, hI'', reassoc_of% hX, hLI]

/-- The abstract form of the naturality of the comparison `T Li^* Rj_* Lε^* ⟶ Li'^* Rj'_* Lε'^* T`
assembled from comparisons `dI`, `ρ`, `dE` of the three functors. -/
theorem comparison_naturality_aux {A B C D A' B' C' D' : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category A'] [Category B'] [Category C'] [Category D']
    {Lε : A ⥤ B} {Rj : B ⥤ C} {Li : C ⥤ D} {Lε' : A' ⥤ B'} {Rj' : B' ⥤ C'} {Li' : C' ⥤ D'}
    {TA : A ⥤ A'} {TB : B ⥤ B'} {TC : C ⥤ C'} {TD : D ⥤ D'}
    (dI : Li ⋙ TD ⟶ TC ⋙ Li') (ρ : Rj ⋙ TC ⟶ TB ⋙ Rj') (dE : Lε ⋙ TB ⟶ TA ⋙ Lε')
    {A₁ A₂ : A} (u : A₁ ⟶ A₂) :
    TD.map ((Lε ⋙ Rj ⋙ Li).map u) ≫
        (dI.app (Rj.obj (Lε.obj A₂)) ≫ Li'.map (ρ.app (Lε.obj A₂) ≫ Rj'.map (dE.app A₂))) =
      (dI.app (Rj.obj (Lε.obj A₁)) ≫ Li'.map (ρ.app (Lε.obj A₁) ≫ Rj'.map (dE.app A₁))) ≫
        (Lε' ⋙ Rj' ⋙ Li').map (TA.map u) := by
  have h1 : TD.map (Li.map (Rj.map (Lε.map u))) ≫ dI.app (Rj.obj (Lε.obj A₂)) =
      dI.app (Rj.obj (Lε.obj A₁)) ≫ Li'.map (TC.map (Rj.map (Lε.map u))) :=
    dI.naturality (Rj.map (Lε.map u))
  have h2 : TC.map (Rj.map (Lε.map u)) ≫ ρ.app (Lε.obj A₂) =
      ρ.app (Lε.obj A₁) ≫ Rj'.map (TB.map (Lε.map u)) :=
    ρ.naturality (Lε.map u)
  have h3 : TB.map (Lε.map u) ≫ dE.app A₂ = dE.app A₁ ≫ Lε'.map (TA.map u) :=
    dE.naturality u
  simp only [Functor.comp_map, Category.assoc]
  rw [reassoc_of% h1, ← Li'.map_comp, ← Li'.map_comp, ← Category.assoc, h2, Category.assoc,
    Category.assoc, ← Rj'.map_comp, h3, Rj'.map_comp, Li'.map_comp, Li'.map_comp]

end Abstract

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- The derived (Pull) isomorphism `L(𝟙)^* ⋙ T ≅ T ⋙ L(𝟙)^*` of the identity is compatible with
the identity isomorphisms `L(𝟙)^* ≅ 𝟭`. -/
theorem derivedUpperStarExtendScalarsIso_id_hom_app_comp (X : Scheme.{u})
    (N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (derivedUpperStarExtendScalarsIso a (𝟙 X)).hom.app N ≫
        (leftDerivedUpperStarId Λ' X).hom.app
          ((Mod.extendScalars (coefficientMap a X)).leftDerivedFunctor.obj N) =
      (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctor.map
        ((leftDerivedUpperStarId Λ X).hom.app N) :=
  hom_app_comp_unit_eq_map_of_comp_aux (leftDerivedUpperStarId Λ X)
    (leftDerivedUpperStarId Λ' X) (derivedUpperStarExtendScalarsIso a (𝟙 X))
    (derivedUpperStarExtendScalarsIso a (𝟙 X ≫ 𝟙 X)).hom
    (leftDerivedUpperStarComp Λ (𝟙 X) (𝟙 X)) (leftDerivedUpperStarComp Λ' (𝟙 X) (𝟙 X)) N _ _
    (derivedUpperStarExtendScalarsIsoCompCoherence a (𝟙 X) (𝟙 X) N)
    (leftDerivedUpperStarComp_id_left_app Λ (𝟙 X) N)
    (leftDerivedUpperStarComp_id_left_app Λ' (𝟙 X) _)
    (derivedUpperStarExtendScalarsIso_hom_app_eqToHom a (Category.id_comp (𝟙 X)) N)

/-- The comparison `NearbyCyclesModel.extendScalarsComparison` is natural in the complex. -/
theorem extendScalarsComparison_naturality {X X' : Scheme.{u}} (M : NearbyCyclesModel X X')
    {A₁ A₂ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (u : A₁ ⟶ A₂) :
    (Mod.extendScalars (coefficientMap a X')).leftDerivedFunctor.map
        ((M.nearbyCycles Λ).map u) ≫ M.extendScalarsComparison a A₂ =
      M.extendScalarsComparison a A₁ ≫ (M.nearbyCycles Λ').map
        ((Mod.extendScalars (coefficientMap a X)).leftDerivedFunctor.map u) :=
  comparison_naturality_aux (derivedUpperStarExtendScalarsIso a M.i).hom
    (derivedUpperStarExtendScalarsPushHom a M.j) (derivedUpperStarExtendScalarsIso a M.ε).hom u

end Langlands.Henniart.Laumon

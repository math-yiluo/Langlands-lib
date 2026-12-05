import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs
import Langlands.Correspondence.Laumon.FourierGenericConcentration
import Langlands.Correspondence.Laumon.InversionTargetEndRestriction

/-!
# The natural representative at infinity of a perverse family

For a functor `K` to bounded constructible complexes on the affine line all of whose values
have perverse Weil realization, the restriction `L(q)^*K` to the punctured trait `η_∞` is
naturally isomorphic to `(𝓗⁻¹(K)|η_∞)[1]`, the lisse sheaf placed in degree `0` and shifted
by `[1]` (`curvePerverseInfinityRepresentative`).

The proof has two parts.

* A functor `P` to the derived category of an abelian category whose values have cohomology
  only in degree `n` is naturally isomorphic to `P ⋙ Hⁿ ⋙ single n`
  (`nonempty_iso_comp_homologyFunctor_comp_singleFunctor`): each value lies in the essential
  image of the fully faithful functor `single n`, so `P` factors through it.
* The restriction of a perverse complex to `η_∞` has cohomology only in degree `-1`, because
  `η_∞` maps to the generic point of the line
  (`isZero_homology_genericPullback_of_isCurvePerverse`). Its degree `-1` cohomology is the
  pullback of `𝓗⁻¹(K)` by the commutation of derived pullback with cohomology, and the change
  of model between `ℓ`-adic sheaves and condensed modules identifies it with the lisse sheaf
  `𝓗⁻¹(K)|η_∞`; finally `single 0 ⋙ [1] ≅ single (-1)`
  (`nonempty_iso_of_concentrated_of_cohomologyIsos` collects these identifications for
  abstract categories).
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Generic

open DerivedCategory

/-- A functor to the derived category of an abelian category whose values have cohomology only
in degree `n` is naturally isomorphic to its degree `n` cohomology placed in degree `n`. -/
theorem nonempty_iso_comp_homologyFunctor_comp_singleFunctor
    {J : Type*} [Category* J] {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (P : J ⥤ DerivedCategory A) (n : ℤ)
    (hP : ∀ j i, i ≠ n → IsZero ((homologyFunctor A i).obj (P.obj j))) :
    Nonempty (P ≅ P ⋙ homologyFunctor A n ⋙ singleFunctor A n) := by
  have hG : ∀ j, (singleFunctor A n).essImage (P.obj j) := by
    intro j
    have : (P.obj j).IsGE n := by
      rw [isGE_iff]
      intro i hi
      exact hP j i (by omega)
    have : (P.obj j).IsLE n := by
      rw [isLE_iff]
      intro i hi
      exact hP j i (by omega)
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (P.obj j) n
    exact ⟨Y, ⟨e.symm⟩⟩
  let e := Functor.essImage.liftFunctorCompIso P (singleFunctor A n) hG
  let f : Functor.essImage.liftFunctor P (singleFunctor A n) hG ≅ P ⋙ homologyFunctor A n :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso A n).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _
  exact ⟨e.symm ≪≫ Functor.isoWhiskerRight f (singleFunctor A n) ≪≫ Functor.associator _ _ _⟩

/-- **A concentrated restriction is a shifted degree-zero complex, abstractly.** Let
`P = K ⋙ ι₁ ⋙ Lε` have cohomology only in degree `n`. Suppose the degree `n` cohomology of `Lε`
is `u` applied to that of its argument (`α`), that `u` corresponds to `a` under equivalences
`E₁`, `E₂` (`β`), that `H ⋙ j` is the degree `n` cohomology of `ι₁` transported along `E₁` and
`a` (`γ`), and that `lc ⋙ ι₂` is `j ⋙ E₂` placed in degree `m = n + 1` (`δ`). Then `P` is
naturally isomorphic to `K ⋙ H ⋙ lc ⋙ ι₂ ⋙ [1]`. -/
theorem nonempty_iso_of_concentrated_of_cohomologyIsos
    {J : Type*} [Category* J] {D₁ : Type*} [Category* D₁] {D₂ : Type*} [Category* D₂]
    {A₁ : Type*} [Category* A₁] [Abelian A₁] [HasDerivedCategory A₁]
    {A₂ : Type*} [Category* A₂] [Abelian A₂] [HasDerivedCategory A₂]
    {S₁ : Type*} [Category* S₁] {S₂ : Type*} [Category* S₂] {T : Type*} [Category* T]
    (K : J ⥤ D₁) (ι₁ : D₁ ⥤ DerivedCategory A₁) (Lε : DerivedCategory A₁ ⥤ DerivedCategory A₂)
    (u : A₁ ⥤ A₂) (E₁ : S₁ ≌ A₁) (E₂ : S₂ ≌ A₂) (a : S₁ ⥤ S₂)
    (H : D₁ ⥤ T) (j : T ⥤ S₂) (lc : T ⥤ D₂) (ι₂ : D₂ ⥤ DerivedCategory A₂)
    (n m : ℤ) (hnm : 1 + n = m)
    (α : homologyFunctor A₁ n ⋙ u ≅ Lε ⋙ homologyFunctor A₂ n)
    (β : u ⋙ E₂.inverse ≅ E₁.inverse ⋙ a)
    (γ : H ⋙ j ≅ (ι₁ ⋙ homologyFunctor A₁ n) ⋙ E₁.inverse ⋙ a)
    (δ : lc ⋙ ι₂ ≅ j ⋙ E₂.functor ⋙ singleFunctor A₂ m)
    (hK : ∀ X i, i ≠ n → IsZero ((homologyFunctor A₂ i).obj (Lε.obj (ι₁.obj (K.obj X))))) :
    Nonempty (K ⋙ ι₁ ⋙ Lε ≅ K ⋙ H ⋙ lc ⋙ ι₂ ⋙ shiftFunctor (DerivedCategory A₂) (1 : ℤ)) := by
  obtain ⟨e⟩ := nonempty_iso_comp_homologyFunctor_comp_singleFunctor (K ⋙ ι₁ ⋙ Lε) n hK
  let β' : u ≅ E₁.inverse ⋙ a ⋙ E₂.functor :=
    (Functor.rightUnitor u).symm ≪≫ Functor.isoWhiskerLeft u E₂.counitIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β E₂.functor ≪≫
      Functor.associator _ _ _
  let φ : ι₁ ⋙ Lε ⋙ homologyFunctor A₂ n ≅ (H ⋙ j) ⋙ E₂.functor :=
    calc ι₁ ⋙ Lε ⋙ homologyFunctor A₂ n ≅ ι₁ ⋙ homologyFunctor A₁ n ⋙ u :=
          Functor.isoWhiskerLeft ι₁ α.symm
      _ ≅ (ι₁ ⋙ homologyFunctor A₁ n) ⋙ E₁.inverse ⋙ a ⋙ E₂.functor :=
          Functor.isoWhiskerLeft (ι₁ ⋙ homologyFunctor A₁ n) β'
      _ ≅ ((ι₁ ⋙ homologyFunctor A₁ n) ⋙ E₁.inverse ⋙ a) ⋙ E₂.functor := Iso.refl _
      _ ≅ (H ⋙ j) ⋙ E₂.functor := Functor.isoWhiskerRight γ.symm E₂.functor
  exact ⟨calc K ⋙ ι₁ ⋙ Lε ≅ (K ⋙ ι₁ ⋙ Lε) ⋙ homologyFunctor A₂ n ⋙ singleFunctor A₂ n := e
    _ ≅ (K ⋙ (H ⋙ j) ⋙ E₂.functor) ⋙ singleFunctor A₂ n :=
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft K φ) (singleFunctor A₂ n)
    _ ≅ (K ⋙ H ⋙ j ⋙ E₂.functor) ⋙ singleFunctor A₂ m ⋙ shiftFunctor _ (1 : ℤ) :=
        Functor.isoWhiskerLeft (K ⋙ H ⋙ j ⋙ E₂.functor)
          ((singleFunctors A₂).shiftIso 1 n m hnm).symm
    _ ≅ (K ⋙ H) ⋙ (lc ⋙ ι₂) ⋙ shiftFunctor _ (1 : ℤ) :=
        Functor.isoWhiskerLeft (K ⋙ H) (Functor.isoWhiskerRight δ.symm (shiftFunctor _ (1 : ℤ)))
    _ ≅ K ⋙ H ⋙ lc ⋙ ι₂ ⋙ shiftFunctor _ (1 : ℤ) := Iso.refl _⟩

end Generic

/-- **The natural representative at infinity of a perverse family** (Laumon 1987, (2.4.2) and
the proof of (2.3.2.1), printed pp. 160–162; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2),
printed p. 102). -/
theorem curvePerverseInfinityRepresentative :
    CurvePerverseInfinityRepresentativeStatement.{u, v, w} := by
  intro k _ _ ℓ _ _ C _ K hK
  exact nonempty_iso_of_concentrated_of_cohomologyIsos K (boundedConstructible _).ι
    L((puncturedEndToLine k .dualInfinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
    ((puncturedEndToLine k .dualInfinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
    (adicSheafEquivCondensedMod ℓ (fourierLine k).left)
    (adicSheafEquivCondensedMod ℓ (puncturedEnd k .dualInfinity))
    ((puncturedEndToLine k .dualInfinity)^*ᵃ[ℓ])
    (lineEndCohomologyFunctor k ℓ .dualInfinity (-1))
    (adicLisseSheaf ℓ (puncturedEnd k .dualInfinity)).ι
    (lisseComplexFunctor ℓ (puncturedEnd k .dualInfinity)) (boundedConstructible _).ι
    (-1) 0 (by norm_num)
    (leftDerivedUpperStarHomologyIso _ _ (-1))
    (upperStarCondensedModInverseIso ℓ _)
    (lineEndCohomologyFunctorCompιIso k ℓ .dualInfinity (-1))
    (ObjectProperty.liftCompιIso _ _ _)
    (fun X i hi => isZero_homology_genericPullback_of_isCurvePerverse ℓ (X := fourierLine k)
      (puncturedEndToLine k .dualInfinity) (fun z => puncturedEndToLine_base k .dualInfinity z)
      (K.obj X) (hK X) i hi)

end Langlands.Henniart.Laumon

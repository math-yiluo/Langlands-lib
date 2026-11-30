import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import WeilConjectures.SixFunctors.ProEtale.Adic.SubobjectStalk

/-!
# Restriction of cohomology sheaves and generic stalks to an open
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section GenericPoint

variable (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U]

/-- The generic point of `X`, as a point of a nonempty open `U`, is the generic point of `U`. -/
theorem genericPoint_open_eq :
    (⟨genericPoint X, genericPoint_mem_open X U⟩ : U) = genericPoint U := by
  apply Subtype.ext
  exact (genericPoint_eq_of_isOpenImmersion U.ι).symm

/-- The specialization map of stalks along an equality of points is an isomorphism. -/
theorem isIso_stalkSpecializes_of_eq {T : Scheme.{u}} {x y : T} (h : x = y) :
    IsIso (T.presheaf.stalkSpecializes (specializes_of_eq h)) := by
  subst h
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `K(U) ≅ K(X)` of function fields for a nonempty open `U` of an integral
scheme `X`: the stalk of `U` at its generic point is the stalk of `X` at the generic point of
`X`. -/
def openFunctionFieldIso : U.toScheme.functionField ≅ X.functionField :=
  haveI := isIso_stalkSpecializes_of_eq (T := U.toScheme) (genericPoint_open_eq X U)
  asIso (U.toScheme.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_open_eq X U)) ≫
    inv (U.ι.stalkMap ⟨genericPoint X, genericPoint_mem_open X U⟩))

set_option backward.isDefEq.respectTransparency false in
/-- Under `openFunctionFieldIso`, the generic point `Spec K(U) → U` of `U` is the generic point
`Spec K(X) → U` of `X` lying in `U` (`curveGenericPoint`). -/
theorem SpecMap_openFunctionFieldIso_hom_fromSpecStalk :
    Spec.map (openFunctionFieldIso X U).hom ≫ U.toScheme.fromSpecStalk (genericPoint U) =
      curveGenericPoint X U := by
  have key := Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := U.toScheme)
    (specializes_of_eq (genericPoint_open_eq X U))
  simp only [openFunctionFieldIso, asIso_hom, Spec.map_comp, Category.assoc]
  rw [key]
  rfl

/-- The isomorphism of algebraic closures `K(U)^alg ≅ K(X)^alg` extending
`openFunctionFieldIso`. -/
def openAlgebraicClosureEquiv :
    AlgebraicClosure U.toScheme.functionField ≃+* AlgebraicClosure X.functionField :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure U.toScheme.functionField)
    (AlgebraicClosure X.functionField) (openFunctionFieldIso X U).commRingCatIsoToRingEquiv

/-- The isomorphism `Spec K(X)^alg ≅ Spec K(U)^alg` of the domains of the generic geometric
points. -/
def openGenericGeometricIso :
    Spec (.of (AlgebraicClosure X.functionField)) ≅
      Spec (.of (AlgebraicClosure U.toScheme.functionField)) :=
  Scheme.Spec.mapIso (openAlgebraicClosureEquiv X U).toCommRingCatIso.op

/-- The generic geometric point of `X` is, up to `openGenericGeometricIso`, the generic geometric
point of a nonempty open `U` followed by the inclusion. -/
theorem openGenericGeometricIso_hom_comp :
    (openGenericGeometricIso X U).hom ≫ genericGeometricPoint U ≫ U.ι = genericGeometricPoint X := by
  have h₁ : CommRingCat.ofHom (algebraMap U.toScheme.functionField
        (AlgebraicClosure U.toScheme.functionField)) ≫
        (openAlgebraicClosureEquiv X U).toCommRingCatIso.hom =
      (openFunctionFieldIso X U).hom ≫
        CommRingCat.ofHom (algebraMap X.functionField (AlgebraicClosure X.functionField)) := by
    ext x
    exact IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  have h₃ : (openGenericGeometricIso X U).hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap U.toScheme.functionField (AlgebraicClosure U.toScheme.functionField))) =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AlgebraicClosure X.functionField))) ≫ Spec.map (openFunctionFieldIso X U).hom := by
    change Spec.map (openAlgebraicClosureEquiv X U).toCommRingCatIso.hom ≫ Spec.map _ = _
    rw [← Spec.map_comp, h₁]
    exact Spec.map_comp _ _
  rw [genericGeometricPoint, genericGeometricPoint]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, reassoc_of% SpecMap_openFunctionFieldIso_hom_fromSpecStalk X U,
    curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι]

end GenericPoint

section Stalk

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The stalk at `e ≫ y` of a sheaf, for an isomorphism `e` of spectra of fields, is its stalk
at `y`: `Γ(Spec K, (e ≫ y)^* G) ≅ Γ(Spec K, e^* y^* G) ≅ Γ(Spec K', y^* G)`. -/
def stalkFunctorIsoComp {Z : Scheme.{u}} {K K' : Type u} [Field K] [Field K']
    (e : Spec (.of K) ≅ Spec (.of K')) (y : Spec (.of K') ⟶ Z)
    (G : Sheaf (Scheme.ProEt.topology Z) (WeilCoefficients.{u} ℓ)) :
    (stalkFunctor ℓ (e.hom ≫ y)).obj G ≅ (stalkFunctor ℓ y).obj G :=
  (Sheaf.Γ _ _).mapIso ((ProEtale.upperStarComp _ e.hom y).app G) ≪≫
    (globalSectionsUpperStarIso _ e).app _

/-- Isomorphic `ℓ`-adic sheaves have generic stalks of the same dimension. -/
theorem finrank_genericStalk_eq_of_iso {Y : Scheme.{u}} [IsIntegral Y] {G G' : AdicSheaf ℓ Y}
    (e : G ≅ G') :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y G) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y G') :=
  ((adicStalkFunctor ℓ (genericGeometricPoint Y) ⋙ WeilCoefficients.toModuleCat ℓ).mapIso
    e).toLinearEquiv.finrank_eq

/-- The generic stalk of the zero sheaf is zero. -/
theorem finrank_genericStalk_eq_zero {Y : Scheme.{u}} [IsIntegral Y] {G : AdicSheaf ℓ Y}
    (hG : IsZero G) : Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y G) = 0 := by
  have h := Functor.map_isZero
    (adicStalkFunctor ℓ (genericGeometricPoint Y) ⋙ WeilCoefficients.toModuleCat ℓ) hG
  have : Subsingleton (genericStalk ℓ Y G) := ModuleCat.isZero_iff_subsingleton.mp h
  exact Module.finrank_zero_of_subsingleton

variable (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U]

/-- **The generic stalk only depends on the restriction to a nonempty open.** For an `ℓ`-adic
sheaf `G` on an integral scheme `X` and a nonempty open `U`, `G_η̄ ≅ (G|_U)_η̄`. -/
def genericStalkRestrictionIso (G : AdicSheaf ℓ X) :
    genericStalk ℓ X G ≅ genericStalk ℓ U ((U.ι)^*ᵃ[ℓ].obj G) :=
  (WeilCoefficients.toModuleCat ℓ).mapIso
    (eqToIso (show (stalkFunctor ℓ (genericGeometricPoint X)).obj ((AdicSheaf.forget X).obj G) =
        (stalkFunctor ℓ ((openGenericGeometricIso X U).hom ≫ genericGeometricPoint U ≫ U.ι)).obj
          ((AdicSheaf.forget X).obj G)
        by rw [openGenericGeometricIso_hom_comp X U]) ≪≫
      stalkFunctorIsoComp ℓ (openGenericGeometricIso X U) _ _ ≪≫
      upperStarStalkIso ℓ U.ι (genericGeometricPoint U) _)

/-- The generic stalks of `G` and of its restriction to a nonempty open have the same
dimension. -/
theorem finrank_genericStalk_restriction (G : AdicSheaf ℓ X) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X G) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ U ((U.ι)^*ᵃ[ℓ].obj G)) :=
  (genericStalkRestrictionIso ℓ X U G).toLinearEquiv.finrank_eq

end Stalk

section UpperStar

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : X ⟶ Y)

/-- The commutation `Hⁿ(-) ⋙ f^* ≅ Lf^* ⋙ Hⁿ(-)` of the cohomology sheaves with the derived
pullback on bounded constructible complexes. -/
def homologyUpperStarComparison (n : ℤ) :
    ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ n) ⋙
        (f.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ≅
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f ⋙
        ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ n) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((f.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapDerivedCategoryHomologyFunctorIso n ≪≫
        Functor.isoWhiskerRight
          (leftDerivedUpperStarIsoMapDerivedCategory (Profinite.padicAlgClRingObj ℓ)
            f.left).symm _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ f).symm _ ≪≫
    Functor.associator _ _ _

/-- **The cohomology sheaves commute with pullback**: `f^* 𝓗ⁿ(K) ≅ 𝓗ⁿ(Lf^* K)`. -/
def curveCohomologySheafUpperStarIso (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    (f.left)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ Y.left K n) ≅
      curveCohomologySheaf ℓ X.left
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj K) n :=
  ((upperStarCondensedModInverseIso ℓ f.left).app _).symm ≪≫
    (adicSheafEquivCondensedMod ℓ X.left).inverse.mapIso
      ((homologyUpperStarComparison ℓ f n).app K)

end UpperStar

section Lisse

variable (ℓ : ℕ) [Fact ℓ.Prime] (U : Scheme.{u}) [CompactSpace U] [QuasiSeparatedSpace U]
  (F : ProEtale.LisseSheaf ℓ U)

/-- The cohomology sheaf `𝓗⁰` of a lisse sheaf viewed as a complex in degree `0` is the sheaf. -/
def curveCohomologySheafLisseComplexIso : curveCohomologySheaf ℓ U (lisseComplex ℓ U F) 0 ≅ F.obj :=
  (adicSheafEquivCondensedMod ℓ U).inverse.mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫
    ((adicSheafEquivCondensedMod ℓ U).unitIso.app F.obj).symm

/-- The cohomology sheaves `𝓗ⁿ`, `n ≠ 0`, of a lisse sheaf viewed as a complex in degree `0`
vanish. -/
theorem isZero_curveCohomologySheaf_lisseComplex {n : ℤ} (hn : n ≠ 0) :
    IsZero (curveCohomologySheaf ℓ U (lisseComplex ℓ U F) n) := by
  have h : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        ((adicSheafEquivCondensedMod ℓ U).functor.obj F.obj))) :=
    (HomologicalComplex.isZero_single_obj_homology _ 0 _ n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app _)
  exact Functor.map_isZero _ h

end Lisse

section ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U)

/-- `j^* j_! F ≅ F` for the extension by zero of a lisse sheaf along `j : U ↪ X`: the inverse
of the unit of `j_! ⊣ j^*`. -/
def zeroExtendedLisseRestrictionIso :
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (openOverHom X U)).obj
        (zeroExtendedLisse k ℓ X U F) ≅ lisseComplex ℓ U F :=
  (asIso (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
    (Profinite.padicAlgClRingObj ℓ) ℓ (openOverHom X U)).unit).symm.app (lisseComplex ℓ U F)

/-- `j^* 𝓗ⁿ(j_! F) ≅ 𝓗ⁿ(F)`, with `F` in degree `0`. -/
def zeroExtendedLisseCohomologyRestrictionIso (n : ℤ) :
    (U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n) ≅
      curveCohomologySheaf ℓ U (lisseComplex ℓ U F) n :=
  curveCohomologySheafUpperStarIso ℓ (openOverHom X U) (zeroExtendedLisse k ℓ X U F) n ≪≫
    (adicSheafEquivCondensedMod ℓ U).inverse.mapIso
      ((DerivedCategory.homologyFunctor _ n).mapIso
        ((boundedConstructible _).ι.mapIso (zeroExtendedLisseRestrictionIso k ℓ X U F)))

/-- `j^* 𝓗⁰(j_! F) ≅ F`. -/
def zeroExtendedLisseCohomologyZeroIso :
    (U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) 0) ≅ F.obj :=
  zeroExtendedLisseCohomologyRestrictionIso k ℓ X U F 0 ≪≫
    curveCohomologySheafLisseComplexIso ℓ U F

/-- `j^* 𝓗ⁿ(j_! F) = 0` for `n ≠ 0`. -/
theorem isZero_zeroExtendedLisseCohomology_restriction {n : ℤ} (hn : n ≠ 0) :
    IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n)) :=
  (isZero_curveCohomologySheaf_lisseComplex ℓ U F hn).of_iso
    (zeroExtendedLisseCohomologyRestrictionIso k ℓ X U F n)

/-- Every cohomology sheaf of `j_! F` is lisse on `U`. -/
theorem isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction (n : ℤ) :
    IsAdicLisseSheaf
      ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n)) := by
  by_cases hn : n = 0
  · subst hn
    exact F.property.of_iso (zeroExtendedLisseCohomologyZeroIso k ℓ X U F).symm
  · exact IsAdicLisseSheaf.of_isZero (isZero_zeroExtendedLisseCohomology_restriction k ℓ X U F hn)

/-- `j^* 𝓗⁰(j_! F) ≅ F` as lisse sheaves on `U`. -/
def zeroExtendedLisseCohomologyZeroLisseIso :
    (⟨_, isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction k ℓ X U F 0⟩ :
      ProEtale.LisseSheaf ℓ U) ≅ F :=
  ObjectProperty.isoMk _ (zeroExtendedLisseCohomologyZeroIso k ℓ X U F)

variable [IsIntegral X.left] [Nonempty U]

/-- The generic stalk of `𝓗ⁿ(j_! F)` has dimension `rank F` for `n = 0` and is zero otherwise. -/
theorem finrank_genericStalk_zeroExtendedLisseCohomology (n : ℤ) :
    Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n)) =
      if n = 0 then lisseRank ℓ U F else 0 := by
  rw [finrank_genericStalk_restriction ℓ X.left U]
  split_ifs with hn
  · subst hn
    exact finrank_genericStalk_eq_of_iso ℓ (zeroExtendedLisseCohomologyZeroIso k ℓ X U F)
  · exact finrank_genericStalk_eq_zero ℓ
      (isZero_zeroExtendedLisseCohomology_restriction k ℓ X U F hn)

/-- **The generic rank of an extension by zero** is the rank of the lisse sheaf:
`r(j_! F) = rank F`. -/
theorem genericRank_zeroExtendedLisse :
    genericRank ℓ X.left (zeroExtendedLisse k ℓ X U F) = lisseRank ℓ U F := by
  rw [genericRank, finsum_eq_single _ 0]
  · simp [finrank_genericStalk_zeroExtendedLisseCohomology]
  · intro n hn
    simp [finrank_genericStalk_zeroExtendedLisseCohomology, hn]

end ZeroExtension

end Langlands.Henniart.Laumon

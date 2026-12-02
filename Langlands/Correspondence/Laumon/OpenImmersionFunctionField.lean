import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.CohomologySheafRestriction

/-!
# Function fields and generic points along an open immersion

For an open immersion `j : Y → X` of integral schemes, `j` carries the generic point of `Y` to
the generic point of `X` and identifies the local rings there. This module records the resulting
isomorphism of function fields `K(X) ≅ K(Y)` (`openImmersionFunctionFieldHom`,
`openImmersionFunctionFieldEquiv`), its compatibility with the generic points
(`SpecMap_openImmersionFunctionFieldHom_fromSpecStalk`) and with the sections over an open
`W ⊆ Y` and its image `j(W)` (`appIso_hom_germToFunctionField`), the induced isomorphisms of
algebraic and of separable closures (`openImmersionAlgebraicClosureEquiv`,
`openImmersionSepClosureEquiv`) and of generic geometric points, and the isomorphism of generic
geometric stalks `(j^* G)_η̄ ≅ G_η̄` of an `ℓ`-adic sheaf `G` on `X`
(`genericStalkOpenImmersionIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section GenericPoint

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j]

/-- The map `K(X) → K(Y)` of function fields induced by an open immersion `j : Y → X` of
integral schemes: the stalk of `X` at its generic point is the stalk at `j(η_Y)`, which `j`
identifies with the stalk of `Y` at `η_Y`. -/
def openImmersionFunctionFieldHom : X.functionField ⟶ Y.functionField :=
  X.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_of_isOpenImmersion j)) ≫
    j.stalkMap (genericPoint Y)

instance : IsIso (openImmersionFunctionFieldHom j) := by
  have := isIso_stalkSpecializes_of_eq (T := X) (genericPoint_eq_of_isOpenImmersion j)
  unfold openImmersionFunctionFieldHom
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Under `openImmersionFunctionFieldHom`, the generic point of `X` is the generic point of `Y`
followed by `j`. -/
theorem SpecMap_openImmersionFunctionFieldHom_fromSpecStalk :
    Spec.map (openImmersionFunctionFieldHom j) ≫ X.fromSpecStalk (genericPoint X) =
      Y.fromSpecStalk (genericPoint Y) ≫ j := by
  rw [openImmersionFunctionFieldHom, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The isomorphism of algebraic closures `K(X)^alg ≅ K(Y)^alg` extending
`openImmersionFunctionFieldHom`. -/
def openImmersionAlgebraicClosureEquiv :
    AlgebraicClosure X.functionField ≃+* AlgebraicClosure Y.functionField :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure X.functionField)
    (AlgebraicClosure Y.functionField)
    (asIso (openImmersionFunctionFieldHom j)).commRingCatIsoToRingEquiv

/-- The isomorphism `Spec K(Y)^alg ≅ Spec K(X)^alg` of the domains of the generic geometric
points. -/
def openImmersionGenericGeometricIso :
    Spec (.of (AlgebraicClosure Y.functionField)) ≅
      Spec (.of (AlgebraicClosure X.functionField)) :=
  Scheme.Spec.mapIso (openImmersionAlgebraicClosureEquiv j).toCommRingCatIso.op

/-- The generic geometric point of `X` is, up to `openImmersionGenericGeometricIso`, the generic
geometric point of `Y` followed by `j`. -/
theorem openImmersionGenericGeometricIso_hom_comp :
    (openImmersionGenericGeometricIso j).hom ≫ genericGeometricPoint X =
      genericGeometricPoint Y ≫ j := by
  have h₁ : CommRingCat.ofHom (algebraMap X.functionField
        (AlgebraicClosure X.functionField)) ≫
        (openImmersionAlgebraicClosureEquiv j).toCommRingCatIso.hom =
      openImmersionFunctionFieldHom j ≫
        CommRingCat.ofHom (algebraMap Y.functionField (AlgebraicClosure Y.functionField)) := by
    ext x
    exact IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  have h₃ : (openImmersionGenericGeometricIso j).hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AlgebraicClosure X.functionField))) =
      Spec.map (CommRingCat.ofHom (algebraMap Y.functionField
        (AlgebraicClosure Y.functionField))) ≫ Spec.map (openImmersionFunctionFieldHom j) := by
    change Spec.map (openImmersionAlgebraicClosureEquiv j).toCommRingCatIso.hom ≫ Spec.map _ = _
    rw [← Spec.map_comp, h₁]
    exact Spec.map_comp _ _
  rw [genericGeometricPoint, genericGeometricPoint, reassoc_of% h₃,
    SpecMap_openImmersionFunctionFieldHom_fromSpecStalk, Category.assoc]

/-- The isomorphism of function fields `K(X) ≃ K(Y)` along an open immersion `j : Y → X`. -/
def openImmersionFunctionFieldEquiv : X.functionField ≃+* Y.functionField :=
  (asIso (openImmersionFunctionFieldHom j)).commRingCatIsoToRingEquiv

/-- `openImmersionFunctionFieldEquiv` is `openImmersionFunctionFieldHom` on elements. -/
theorem openImmersionFunctionFieldEquiv_apply (a : X.functionField) :
    openImmersionFunctionFieldEquiv j a = (openImmersionFunctionFieldHom j).hom a :=
  rfl

/-- The separable closure of `K(Y)` as a `K(X)`-algebra through `K(X) ≃ K(Y)`. -/
abbrev openImmersionSepClosureAlgebra :
    Algebra X.functionField (SeparableClosure Y.functionField) :=
  ((algebraMap Y.functionField (SeparableClosure Y.functionField)).comp
    (openImmersionFunctionFieldEquiv j).toRingHom).toAlgebra

/-- `K(Y)^sep` is a separable closure of `K(X)` through `K(X) ≃ K(Y)`. -/
theorem isSepClosure_openImmersionSepClosureAlgebra :
    letI := openImmersionSepClosureAlgebra j
    IsSepClosure X.functionField (SeparableClosure Y.functionField) := by
  let := openImmersionSepClosureAlgebra j
  refine ⟨inferInstance, ?_⟩
  refine Algebra.IsSeparable.of_equiv_equiv (openImmersionFunctionFieldEquiv j).symm
    (RingEquiv.refl _) ?_
  ext a
  simp [RingHom.algebraMap_toAlgebra]

/-- An isomorphism `K(X)^sep ≃ K(Y)^sep` of separable closures extending
`openImmersionFunctionFieldEquiv`. -/
def openImmersionSepClosureEquiv :
    SeparableClosure X.functionField ≃+* SeparableClosure Y.functionField :=
  letI := openImmersionSepClosureAlgebra j
  haveI := isSepClosure_openImmersionSepClosureAlgebra j
  (IsSepClosure.equiv X.functionField (SeparableClosure X.functionField)
    (SeparableClosure Y.functionField)).toRingEquiv

/-- `openImmersionSepClosureEquiv` extends `openImmersionFunctionFieldEquiv`. -/
theorem openImmersionSepClosureEquiv_algebraMap (a : X.functionField) :
    openImmersionSepClosureEquiv j
        (algebraMap X.functionField (SeparableClosure X.functionField) a) =
      algebraMap Y.functionField (SeparableClosure Y.functionField)
        (openImmersionFunctionFieldEquiv j a) := by
  let := openImmersionSepClosureAlgebra j
  have := isSepClosure_openImmersionSepClosureAlgebra j
  exact (IsSepClosure.equiv X.functionField (SeparableClosure X.functionField)
    (SeparableClosure Y.functionField)).commutes a

/-- The image of a nonempty open under an open immersion is nonempty. -/
instance nonempty_image_of_isOpenImmersion (W : Y.Opens) [Nonempty W] : Nonempty (j ''ᵁ W) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨⟨j w.1, w.1, w.2, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `Γ(X, j(W)) ≅ Γ(Y, W)` is compatible with the restrictions to the function
fields and `openImmersionFunctionFieldHom`. -/
theorem appIso_hom_germToFunctionField (W : Y.Opens) [Nonempty W] :
    (j.appIso W).hom ≫ Y.germToFunctionField W =
      X.germToFunctionField (j ''ᵁ W) ≫ openImmersionFunctionFieldHom j := by
  rw [Scheme.Hom.appIso_hom, openImmersionFunctionFieldHom]
  simp only [Scheme.germToFunctionField, Category.assoc, TopCat.Presheaf.germ_res,
    TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

/-- Elementwise form of `appIso_hom_germToFunctionField`. -/
theorem algebraMap_appIso_hom (W : Y.Opens) [Nonempty W] (r : Γ(X, j ''ᵁ W)) :
    algebraMap Γ(Y, W) Y.functionField ((j.appIso W).hom r) =
      openImmersionFunctionFieldEquiv j (algebraMap Γ(X, j ''ᵁ W) X.functionField r) :=
  congrArg (fun φ => φ.hom r) (appIso_hom_germToFunctionField j W)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The generic stalk along an open immersion.** For an open immersion `j : Y → X` of integral
schemes and an `ℓ`-adic sheaf `G` on `X`, `(j^* G)_η̄ ≅ G_η̄`. -/
def genericStalkOpenImmersionIso (G : AdicSheaf ℓ X) :
    genericStalk ℓ Y ((j)^*ᵃ[ℓ].obj G) ≅ genericStalk ℓ X G :=
  (WeilCoefficients.toModuleCat ℓ).mapIso
    ((upperStarStalkIso ℓ j (genericGeometricPoint Y) _).symm ≪≫
      eqToIso (show (stalkFunctor ℓ (genericGeometricPoint Y ≫ j)).obj
          ((AdicSheaf.forget X).obj G) =
        (stalkFunctor ℓ ((openImmersionGenericGeometricIso j).hom ≫
          genericGeometricPoint X)).obj ((AdicSheaf.forget X).obj G)
        by rw [openImmersionGenericGeometricIso_hom_comp]) ≪≫
      stalkFunctorIsoComp ℓ (openImmersionGenericGeometricIso j) _ _)

/-- The generic stalks of `G` and of its pullback along an open immersion have the same
dimension. -/
theorem finrank_genericStalk_openImmersion (G : AdicSheaf ℓ X) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y ((j)^*ᵃ[ℓ].obj G)) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X G) :=
  (genericStalkOpenImmersionIso j ℓ G).toLinearEquiv.finrank_eq

end GenericPoint

end Langlands.Henniart.Laumon

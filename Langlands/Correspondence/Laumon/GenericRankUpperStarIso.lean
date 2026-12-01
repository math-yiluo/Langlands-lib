import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients

/-!
# Generic ranks under pullback along an isomorphism

An isomorphism `f : X ⟶ Y` of integral schemes carries the generic geometric point of `X` to the
generic geometric point of `Y`, up to an isomorphism of the spectra of the algebraic closures of
the function fields (`exists_genericGeometricPoint_comp_eq`). Since the geometric stalk of a
pullback `g^*M` at `s` is the geometric stalk of `M` at `s ≫ g`
(`geometricStalkDimension_upperStar`), the generic stalks of `f^*M` and `M` have the same
dimension (`finrank_genericStalk_upperStar_of_isIso`), and the generic rank of a bounded
constructible complex is unchanged by pullback along an isomorphism of integral separated schemes
of finite type over a field (`genericRank_upperStar_of_isIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section GenericPoint

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsIso f]


/-- An isomorphism of integral schemes carries the generic geometric point to the generic
geometric point, up to an isomorphism of the spectra of the algebraic closures of the function
fields. -/
theorem exists_genericGeometricPoint_comp_eq :
    ∃ φ : Spec (.of (AlgebraicClosure X.functionField)) ≅
        Spec (.of (AlgebraicClosure Y.functionField)),
      genericGeometricPoint X ≫ f = φ.hom ≫ genericGeometricPoint Y := by
  have hη : f.base (genericPoint X) = genericPoint Y := genericPoint_eq_of_isOpenImmersion f
  have := isIso_stalkSpecializes_of_eq (T := Y) hη
  let ψ : Y.functionField ≅ X.functionField :=
    asIso (Y.presheaf.stalkSpecializes (specializes_of_eq hη) ≫ f.stalkMap (genericPoint X))
  let σ := IsAlgClosure.equivOfEquiv (AlgebraicClosure Y.functionField)
    (AlgebraicClosure X.functionField) ψ.commRingCatIsoToRingEquiv
  refine ⟨Scheme.Spec.mapIso σ.toCommRingCatIso.op, ?_⟩
  have h₁ : CommRingCat.ofHom (algebraMap Y.functionField (AlgebraicClosure Y.functionField)) ≫
        σ.toCommRingCatIso.hom =
      ψ.hom ≫ CommRingCat.ofHom (algebraMap X.functionField (AlgebraicClosure X.functionField)) := by
    ext x
    exact IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  change _ = Spec.map σ.toCommRingCatIso.hom ≫ _
  rw [genericGeometricPoint, genericGeometricPoint]
  simp only [Category.assoc]
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk f,
    ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hη)]
  simp only [← Category.assoc, ← Spec.map_comp]
  rw [h₁]
  rfl

end GenericPoint

section Rank

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The geometric stalk of a pullback `g^* M` at `s` is the geometric stalk of `M` at `s ≫ g`. -/
theorem geometricStalkDimension_upperStar {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : AdicSheaf ℓ Z)
    {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ Y) :
    geometricStalkDimension ((g)^*ᵃ[ℓ].obj M) s = geometricStalkDimension M (s ≫ g) :=
  ((AdicSheaf.forget _ ⋙ Sheaf.Γ _ _ ⋙ WeilCoefficients.toModuleCat ℓ).mapIso
    ((adicUpperStarComp ℓ s g).app M)).toLinearEquiv.finrank_eq.symm

/-- The generic stalk of the pullback of an `ℓ`-adic sheaf along an isomorphism of integral
schemes has the dimension of the generic stalk of the sheaf. -/
theorem finrank_genericStalk_upperStar_of_isIso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsIso f] (M : AdicSheaf ℓ Y) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X ((f)^*ᵃ[ℓ].obj M)) =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y M) := by
  obtain ⟨φ, hφ⟩ := exists_genericGeometricPoint_comp_eq f
  change geometricStalkDimension _ _ = geometricStalkDimension _ _
  rw [geometricStalkDimension_upperStar, hφ, geometricStalkDimension_iso_comp]

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [IsIntegral X.left] [IsIntegral Y.left]

/-- **The generic rank is unchanged by pullback along an isomorphism**: for an isomorphism
`f : X ⟶ Y` of integral separated schemes of finite type over `k`, `r(f^* K) = r(K)`. -/
theorem genericRank_upperStar_of_isIso (f : X ⟶ Y) [IsIso f.left]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    genericRank ℓ X.left ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj K) =
      genericRank ℓ Y.left K := by
  refine finsum_congr fun i ↦ ?_
  rw [← finrank_genericStalk_eq_of_iso ℓ (curveCohomologySheafUpperStarIso ℓ f K i),
    finrank_genericStalk_upperStar_of_isIso]

end Rank

end Langlands.Henniart.Laumon

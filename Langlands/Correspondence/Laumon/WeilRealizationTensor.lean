import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero
import Langlands.Correspondence.Laumon.NativeLisseTensor
import WeilConjectures.CategoryTheory.Endofunctor.StrictPairTensor

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace CategoryTheory.Endofunctor.IsoAlgebra

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : C ⥤ C) [P.Monoidal]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tensoring by isomorphic objects with Frobenius structure gives isomorphic functors. -/
def tensorWithIsoOfIso {L M : IsoAlgebra P} (e : L ≅ M) :
    tensorWith P L.str ≅ tensorWith P M.str := by
  let b : L.carrier ≅ M.carrier := (forget P).mapIso e
  refine NatIso.ofComponents (fun K ↦ isoMk (tensorIso (Iso.refl K.carrier) b) ?_) ?_
  · change P.map (𝟙 K.carrier ⊗ₘ b.hom) ≫
      (Functor.OplaxMonoidal.δ P K.carrier M.carrier ≫ (K.str.hom ⊗ₘ M.str.hom)) =
      (Functor.OplaxMonoidal.δ P K.carrier L.carrier ≫ (K.str.hom ⊗ₘ L.str.hom)) ≫
        (𝟙 K.carrier ⊗ₘ b.hom)
    have h : P.map b.hom ≫ M.str.hom = L.str.hom ≫ b.hom := e.hom.hom.h
    erw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, P.map_id]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, h]
  · intro K K' a
    apply IsoAlgebra.hom_ext
    change (a.hom.f ⊗ₘ 𝟙 L.carrier) ≫ (𝟙 K'.carrier ⊗ₘ b.hom) =
      (𝟙 K.carrier ⊗ₘ b.hom) ≫ (a.hom.f ⊗ₘ 𝟙 M.carrier)
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      Category.id_comp, Category.comp_id]

end CategoryTheory.Endofunctor.IsoAlgebra

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D₀" => geometricFiberWeilLowerStar Λ X.hom
local notation "E" => ProEtaleWeilSheaf.condensedEquivalence k ℓ X.left

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Compare tensor with a flat arithmetic sheaf in degree zero and tensor with a lisse Weil
sheaf by deriving the corresponding sheaf-level isomorphisms. -/
def weilRealizationLisseTensorIsoOfSheafComparison
    (B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj Λ X.left))
    (hB : ObjectProperty.flat B) (K : Dᵇc(X.left)⟦Λ⟧)
    (eK : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B)
    (L : WeilSheaf k ℓ X.left) (hL : L.IsLisse) {T : _ ⥤ _}
    (eDescent : tensorRight B ⋙ D₀ ≅ D₀ ⋙ T)
    (eCoefficient : ProEtaleWeilSheaf.tensorFunctor k ℓ X.left L.obj ⋙ (E).functor ≅ (E).functor ⋙ T) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    tensorRight K ⋙ weilRealization k ℓ X ≅ weilRealization k ℓ X ⋙ WeilComplex.tensorLisse L hL := by
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  let coefficientEquiv := E
  let fibre := D₀
  let S := ProEtaleWeilSheaf.tensorFunctor k ℓ X.left L.obj
  let R₀ := fibre ⋙ coefficientEquiv.inverse
  let A := (boundedConstructible (condensedRingObj Λ X.left)).ι
  let P := WeilComplex.objectProperty k ℓ X.left
  haveI : coefficientEquiv.inverse.Additive := Functor.additive_of_preserves_binary_products _
  haveI : fibre.Additive := inferInstanceAs (D₀).Additive
  haveI : PreservesFiniteLimits fibre := inferInstanceAs (PreservesFiniteLimits D₀)
  haveI : PreservesFiniteColimits fibre := inferInstanceAs (PreservesFiniteColimits D₀)
  haveI : PreservesFiniteLimits R₀ := comp_preservesFiniteLimits fibre coefficientEquiv.inverse
  haveI : PreservesFiniteColimits R₀ := comp_preservesFiniteColimits fibre coefficientEquiv.inverse
  haveI : R₀.Additive := Functor.additive_of_preserves_binary_products _
  letI : PreservesFiniteLimits (tensorRight B) := hB.tensorRight.preservesFiniteLimits
  letI : PreservesFiniteLimits S := preservesFiniteLimits_of_natIso
    (ProEtaleWeilSheaf.tensorIhomDualFunctorIso L hL).symm
  letI : S.IsLeftAdjoint := (ProEtaleWeilSheaf.tensorIhomAdjunction k ℓ X.left L.obj).isLeftAdjoint
  letI : S.Additive := (ProEtaleWeilSheaf.tensorIhomAdjunction k ℓ X.left L.obj).left_adjoint_additive
  let cancel : R₀ ⋙ coefficientEquiv.functor ≅ fibre :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft fibre coefficientEquiv.counitIso ≪≫
      Functor.rightUnitor _
  let sheafTensor : tensorRight B ⋙ R₀ ≅ R₀ ⋙ S :=
    (coefficientEquiv.fullyFaithfulFunctor.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (tensorRight B) cancel ≪≫ eDescent ≪≫
        Functor.isoWhiskerRight cancel.symm T ≪≫ Functor.isoWhiskerLeft R₀ eCoefficient.symm)
  let arithmeticTensor : tensorRight K ⋙ A ≅ A ⋙ (tensorRight B).mapDerivedCategory :=
    Functor.isoWhiskerLeft A (((curriedTensor _).flip.mapIso eK) ≪≫ derivedTensorRightSingleIso Λ B hB)
  let realization : weilRealization k ℓ X ⋙ P.ι ≅ A ⋙ R₀.mapDerivedCategory :=
    Functor.isoWhiskerLeft A (Functor.mapDerivedCategoryCompIso fibre coefficientEquiv.inverse)
  apply (P.fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (tensorRight K) realization ≪≫
    Functor.isoWhiskerRight arithmeticTensor R₀.mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft A (Functor.mapDerivedCategoryCompIsoOfIso sheafTensor) ≪≫
    Functor.isoWhiskerRight realization.symm S.mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft (weilRealization k ℓ X) (WeilComplex.tensorLisseCompInclusionIso L hL).symm

end Langlands.Henniart.Laumon


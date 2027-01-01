import Langlands.Geometry.Perverse.DescentTensorDerived
import Langlands.Geometry.Perverse.WeilTensor
import Langlands.Geometry.Perverse.ArithmeticMixed

/-! # Tensor products and arithmetic Weil realization -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Langlands.Henniart.Laumon
open ProEtale ProEtale.CondensedRing
open scoped CategoryTheory.Obj
namespace Langlands.Geometry.Perverse.WeightAmplification

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A]
  {F G : A ⥤ B} {T : B × B ⥤ B}

private def tensorChange (e : F ≅ G) (s : Functor.uncurry.obj (curriedTensor A) ⋙ G ≅
    G.prod G ⋙ T) : Functor.uncurry.obj (curriedTensor A) ⋙ F ≅ F.prod F ⋙ T :=
  Functor.isoWhiskerLeft _ e ≪≫ s ≪≫ Functor.isoWhiskerRight (NatIso.prod e.symm e.symm) T

private def tensorFixed (s : Functor.uncurry.obj (curriedTensor A) ⋙ F ≅ F.prod F ⋙ T)
    (M : A) : tensorRight M ⋙ F ≅ F ⋙ Prod.sectL _ (F.obj M) ⋙ T := by
  refine NatIso.ofComponents (fun N ↦ s.app (N, M)) ?_
  intro N N' f
  have h := s.hom.naturality (Prod.mkHom f (𝟙 M))
  change F.map (f ▷ M ≫ ((curriedTensor A).obj N').map (𝟙 M)) ≫ s.hom.app (N', M) =
    s.hom.app (N, M) ≫ T.map (Prod.mkHom (F.map f) (F.map (𝟙 M))) at h
  erw [((curriedTensor A).obj N').map_id, Category.comp_id, F.map_id] at h
  exact h
end

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

set_option maxHeartbeats 400000 in
def realizationTensorRight (K : Db ℓ X.left) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let R := weilRealization k ℓ X
    tensorRight K ⋙ R ≅ R ⋙ Prod.sectL _ (R.obj K) ⋙ WeilComplex.nativeConstructibleTensor k ℓ X.left := by
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let D := geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom
  let E := ProEtaleWeilSheaf.condensedEquivalence k ℓ X.left
  let J := (boundedConstructible (coeff ℓ X.left)).ι
  let P := WeilComplex.objectProperty k ℓ X.left
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let e := Functor.mapDerivedCategoryCompIso D E.inverse
  let t := tensorChange e (derivedDescentTensor k ℓ X.left)
  apply (P.fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft J (tensorFixed t K.obj)

end Langlands.Geometry.Perverse.WeightAmplification

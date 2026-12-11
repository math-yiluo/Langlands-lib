import Langlands.Geometry.LambdaAdicCoherentComparisonInputs
import Langlands.Geometry.LambdaAdicAmbientPullbackCoherence

/-! # Coherence of the canonical λ-adic pullback comparison -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz EtaleInverseImage

attribute [local instance 30000] coherentInputDerived

private theorem hom_ext_of_heq {C : Type*} [Category* C] {Q : ObjectProperty C}
    {X Y : Q.FullSubcategory} {f g : X ⟶ Y} {A B : C} {a b : A ⟶ B}
    (h : a = b) (hf : HEq f.hom a) (hg : HEq g.hom b) : f = g :=
  ObjectProperty.hom_ext Q (hf.trans (h.heq.trans hg.symm)).eq

section Restriction

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
  [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)
  {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
  (hL : PreservesLisse 𝒪) (hB : AmbientBounded P Ω)

private theorem restrictAmbientIdentity (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left) :
    (realizationPullbackMap (𝟙 X.base) (hB X) (hB X) (hL (CommaMorphism.left (𝟙 X.base)))).app S ≫
        (realizationFunctor P X.base.left (hB X)).map
          (ObjectProperty.homMk (Functor.whiskerLeft S.obj (inverseImageId 𝒪 X.base.left).hom)) =
      (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ X.base).hom.app
        ((realizationFunctor P X.base.left (hB X)).obj S) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let A := (realizationFunctor P X.base.left (hB X)).obj S
  ext1
  change (ambientPullbackMap P (𝟙 X.base.left)).app S.obj ≫
      (ambientRealization P X.base.left).map
        (Functor.whiskerLeft S.obj (inverseImageId 𝒪 X.base.left).hom) =
    ((boundedConstructibleUpperStarId Λ ℓ X.base).hom.app A).hom
  exact (ambientPullbackMap_id P X.base.left S.obj).trans
    (boundedConstructibleUpperStarId_hom_app_hom Λ ℓ X.base A).symm

private theorem ambientCompositionWithRestrictedIso {X Y Z : SeparatedFiniteType Ω}
    (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base) (S : LisseSystems 𝒪 X.base.left) :
    (ambientPullbackMap P (f.left ≫ g.left)).app S.obj ≫
      (ambientRealization P Z.base.left).map
        (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
          (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv) =
    ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
        ((realizationFunctor P X.base.left (hB X)).obj S)).hom ≫
      L((f.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map ((ambientPullbackMap P g.left).app S.obj) ≫
      (ambientPullbackMap P f.left).app (S.obj ⋙ inverseImage g.left 𝒪) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let A := (realizationFunctor P X.base.left (hB X)).obj S
  let a := L((f.left)^*⟦Λ⟧).map ((ambientPullbackMap P g.left).app S.obj)
  let b := (ambientPullbackMap P f.left).app (S.obj ⋙ inverseImage g.left 𝒪)
  exact (ambientPullbackMap_comp P f.left g.left S.obj).trans
    (congrArg (fun c ↦ c ≫ a ≫ b)
      (boundedConstructibleUpperStarComp_hom_app_hom Λ ℓ f g A).symm)

omit [IsLocalRing 𝒪] in
private theorem ambientPullbackMap_comp_map_heq {X Z : Scheme.{u}} {f g : Z ⟶ X} (e : f = g)
    (M : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) {N : ℕᵒᵖ ⥤ ModuleSheaf Z 𝒪}
    {a : M ⋙ inverseImage f 𝒪 ⟶ N} {b : M ⋙ inverseImage g 𝒪 ⟶ N} (h : HEq a b) :
    HEq ((ambientPullbackMap P f).app M ≫ (ambientRealization P Z).map a)
      ((ambientPullbackMap P g).app M ≫ (ambientRealization P Z).map b) := by
  subst g
  cases h
  rfl

private theorem restrictAmbientComposition {X Y Z : SeparatedFiniteType Ω}
    (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base) (S : LisseSystems 𝒪 X.base.left) :
    (realizationPullbackMap (f ≫ g) (hB X) (hB Z) (hL (CommaMorphism.left (f ≫ g)))).app S ≫
      (realizationFunctor P Z.base.left (hB Z)).map
        (ObjectProperty.homMk
          (Y := (systemPullback f.left (hL f.left)).obj ((systemPullback g.left (hL g.left)).obj S))
          (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
            (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv)) =
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
        ((realizationFunctor P X.base.left (hB X)).obj S) ≫
      (ordinaryPullback ℓ f).map ((realizationPullbackMap g (hB X) (hB Y) (hL g.left)).app S) ≫
      (realizationPullbackMap f (hB Y) (hB Z) (hL f.left)).app ((systemPullback g.left (hL g.left)).obj S) := by
  refine hom_ext_of_heq (ambientCompositionWithRestrictedIso P hB f g S) ?_ ?_
  · let τ := Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
      (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv
    refine HEq.trans (b := (ambientPullbackMap P (f ≫ g).left).app S.obj ≫
      (ambientRealization P Z.base.left).map τ) ?_ ?_
    · rfl
    · exact ambientPullbackMap_comp_map_heq P (Over.comp_left _ _ _ f g) S.obj
        (HEq.rfl : HEq τ τ)
  · rfl

end Restriction

/-- The canonical pullback comparisons of the λ-adic realization respect identities and
composition. -/
theorem canonicalPullbackCoherent : CanonicalPullbackCoherentStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ _ hℓ P
  let : Fact (ringChar Ω).Prime :=
    ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  let : Fact (ringChar Ω ≠ ℓ) :=
    ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  intro hL _ hB
  exact ⟨restrictAmbientIdentity P hL hB, fun f g S ↦ restrictAmbientComposition P hL hB f g S⟩

end Langlands.Geometry.LambdaAdicRealization

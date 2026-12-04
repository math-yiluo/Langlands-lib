import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategoryBraided

/-!
# Tensoring on the right with a fixed complex: commutation with extension by zero and pullback

For functors `F` and endofunctors `τ`, `τ'`, an isomorphism `τ ⋙ F ≅ F ⋙ τ'` says that `F`
commutes with `τ` and `τ'`. This module gives such isomorphisms for `τ` and `τ'` tensoring on the
right with a fixed complex, on the derived categories of module objects over the pro-étale
coefficient ring `condensedRingObj Λ X` of weil-conjectures:

* `openImmersionProjectionNatIso`: for an open immersion `j : U → X` and a complex `N` on `X`,
  `D(j_!)(M ⊗ Lj^* N) ≅ D(j_!) M ⊗ N` naturally in `M`, the derived projection formula for the
  extension by zero;
* `leftDerivedUpperStarTensorRightIso`: for a morphism `g`, `Lg^*(M ⊗ N) ≅ Lg^* M ⊗ Lg^* N`
  naturally in `M`, the monoidal structure of the derived pullback;
* `tensorRightBraidingIso`: `(M ⊗ X) ⊗ Y ≅ (M ⊗ Y) ⊗ X` naturally in `M`, in any braided
  monoidal category, for example the derived category of module objects with the braiding
  `DerivedCategory.braidedCategory'`;
* `commIsoComp`: two such isomorphisms paste along a composite of functors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.ProEtale

section Generic

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]

/-- **Pasting of commutation isomorphisms**: if `F` commutes with `τ₁` and `τ₂`
(`τ₁ ⋙ F ≅ F ⋙ τ₂`) and `G` with `τ₂` and `τ₃`, then `F ⋙ G` commutes with `τ₁` and `τ₃`. -/
def commIsoComp {τ₁ : C₁ ⥤ C₁} {τ₂ : C₂ ⥤ C₂} {τ₃ : C₃ ⥤ C₃} {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃}
    (n : τ₁ ⋙ F ≅ F ⋙ τ₂) (m : τ₂ ⋙ G ≅ G ⋙ τ₃) : τ₁ ⋙ F ⋙ G ≅ (F ⋙ G) ⋙ τ₃ :=
  (Functor.associator τ₁ F G).symm ≪≫ Functor.isoWhiskerRight n G ≪≫ Functor.associator F τ₂ G ≪≫
    Functor.isoWhiskerLeft F m ≪≫ (Functor.associator F G τ₃).symm

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- Tensoring on the right with isomorphic objects gives isomorphic functors, through any functor
`F`: `tensorRight X ⋙ F ≅ tensorRight Y ⋙ F` for `X ≅ Y`. -/
def tensorRightCompIsoOfIso {𝒟 : Type*} [Category 𝒟] {X Y : 𝒞} (e : X ≅ Y) (F : 𝒞 ⥤ 𝒟) :
    tensorRight X ⋙ F ≅ tensorRight Y ⋙ F :=
  Functor.isoWhiskerRight ((tensoringRight 𝒞).mapIso e) F

/-- **Tensoring on the right twice, in either order**: in a braided monoidal category,
`(M ⊗ X) ⊗ Y ≅ (M ⊗ Y) ⊗ X` naturally in `M`, by the associator and the braiding `β_ X Y`. -/
def tensorRightBraidingIso [BraidedCategory 𝒞] (X Y : 𝒞) :
    tensorRight X ⋙ tensorRight Y ≅ tensorRight Y ⋙ tensorRight X :=
  (tensorRightTensor X Y).symm ≪≫ (tensoringRight 𝒞).mapIso (β_ X Y) ≪≫ tensorRightTensor Y X

end Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- **The projection formula for the extension by zero, natural in the first factor**: for an
open immersion `j : U → X` and a complex `N` on `X`,
`D(j_!)(M ⊗ Lj^* N) ≅ D(j_!) M ⊗ N` naturally in `M`
(`openImmersionProjectionIso`, the projection map of `D(j_!) ⊣ Lj^*`). -/
def openImmersionProjectionNatIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    tensorRight (L((j)^*⟦Λ⟧).obj N) ⋙ D((j)_!open⟦Λ⟧) ≅ D((j)_!open⟦Λ⟧) ⋙ tensorRight N :=
  NatIso.ofComponents (fun M ↦ openImmersionProjectionIso Λ j M N)
    (fun g ↦ NatTrans.congr_app ((openImmersionProjectionComparison' Λ j).naturality g) N)

/-- **The projection formula with a rewritten pullback**: for an open immersion `j : U → X`, a
complex `N` on `X` and an isomorphism `e : Lj^* N ≅ M'`,
`D(j_!)(M ⊗ M') ≅ D(j_!) M ⊗ N` naturally in `M`. -/
def openImmersionProjectionNatIsoOfIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {M' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))} (e : L((j)^*⟦Λ⟧).obj N ≅ M') :
    tensorRight M' ⋙ D((j)_!open⟦Λ⟧) ≅ D((j)_!open⟦Λ⟧) ⋙ tensorRight N :=
  tensorRightCompIsoOfIso e.symm _ ≪≫ openImmersionProjectionNatIso Λ j N

/-- **Pullback of a tensor product, natural in the first factor**: for a morphism `g : Y → X`, a
complex `N` on `X` and an isomorphism `e : Lg^* N ≅ N'`, `Lg^*(M ⊗ N) ≅ Lg^* M ⊗ N'` naturally in
`M`, by the monoidal structure of `Lg^*` (`Functor.Monoidal.commTensorRight`). -/
def leftDerivedUpperStarTensorRightIso {Y X : Scheme.{u}} (g : Y ⟶ X)
    {N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {N' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (e : L((g)^*⟦Λ⟧).obj N ≅ N') :
    tensorRight N ⋙ L((g)^*⟦Λ⟧) ≅ L((g)^*⟦Λ⟧) ⋙ tensorRight N' :=
  (Functor.Monoidal.commTensorRight L((g)^*⟦Λ⟧) N).symm ≪≫
    Functor.isoWhiskerLeft L((g)^*⟦Λ⟧) ((tensoringRight _).mapIso e)

end Langlands.ProEtale
